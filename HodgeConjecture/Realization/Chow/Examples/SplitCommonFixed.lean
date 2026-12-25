module

public import HodgeConjecture.LinearAlgebra.CommonFixed
public import HodgeConjecture.Realization.Chow.Examples.SplitResidualVanishing
import Mathlib.Tactic.NormNum

/-!
# Common fixed tests on split Chow correspondences

The family consists of diagonal conjugations on the actual rational
correspondence algebra. Its common fixed functionals factor through
restriction to the diagonal exactly when the weights distinguish labels.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.SplitCommonFixed

open SplitChowCorrespondence SplitResidualProbes SplitDiagonalAction CommonFixed

universe u
variable (K : Type u) [Field K] {I : Type u} [Fintype I] [DecidableEq I]
    {ι : Type*} (t : ι → I → ℚˣ)

def action (s : ι) : Module.End ℚ (EndAlgebra K I) :=
  (conjugate K (t s)).toLinearEquiv.toLinearMap

/-- An edge belongs to the joint variation space exactly when at least
one of the chosen operators distinguishes its endpoints. -/
theorem edge_mem_iff (i j : I) :
    edge K i j ∈ variations (action K t) ↔ ∃ s, t s i ≠ t s j := by
  constructor
  · intro he
    by_contra h
    have ht : ∀ s, t s i = t s j := fun s ↦ Classical.byContradiction fun e ↦ h ⟨s, e⟩
    let φ := (Matrix.entryLinearMap ℚ ℚ j i).comp (matrixAlgEquiv K I).toLinearEquiv.toLinearMap
    have hf : φ ∈ fixedDual (action K t) := by
      rw [mem_fixedDual]
      intro s
      apply LinearMap.ext
      intro x
      change matrixAlgEquiv K I (conjugate K (t s) x) j i = matrixAlgEquiv K I x j i
      rw [conjugate_entries, ht, div_self (t s j).ne_zero, one_mul]
    rw [fixedDual_eq] at hf
    have hz := (Submodule.mem_dualAnnihilator φ).mp hf _ he
    change matrixAlgEquiv K I (edge K i j) j i = 0 at hz
    simp [edge_entries] at hz
  · rintro ⟨s, hs⟩
    let a : ℚ := (t s j : ℚ) / (t s i : ℚ)
    have ha : 1 - a ≠ 0 := by
      intro h
      exact hs (Units.ext ((div_eq_one_iff_eq (t s i).ne_zero).mp (sub_eq_zero.mp h).symm).symm)
    apply ((variations (action K t)).smul_mem_iff ha).mp
    apply le_iSup (fun k ↦ LinearMap.range (1 - action K t k)) s
    refine ⟨edge K i j, ?_⟩
    change edge K i j - conjugate K (t s) (edge K i j) = _
    rw [conjugate_edge, sub_smul, one_smul]

theorem variations_le_residual : variations (action K t) ≤ residual K I := by
  refine iSup_le fun s ↦ ?_
  rintro _ ⟨x, rfl⟩
  change x - conjugate K (t s) x ∈ residual K I
  rw [mem_residual_iff]
  intro j
  rw [map_sub, Matrix.sub_apply, conjugate_entries, div_self (t s j).ne_zero, one_mul, sub_self]

theorem variations_eq_iff :
    variations (action K t) = residual K I ↔ Function.Injective (fun i s ↦ t s i) := by
  constructor
  · intro h i j he
    by_contra hij
    have hx := edge_mem_residual K hij
    rw [← h, edge_mem_iff] at hx
    obtain ⟨s, hs⟩ := hx
    exact hs (congrFun he s)
  · intro hinj
    refine le_antisymm (variations_le_residual K t) ?_
    let D := variations (action K t)
    have hz : ∀ x ∈ residual K I, D.mkQ x = 0 := by
      apply (vanishes_on_residual_iff_edges K D.mkQ).mpr
      intro i j hij
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      apply (edge_mem_iff K t i j).mpr
      by_contra h
      exact hij (hinj (funext fun s ↦ Classical.byContradiction fun e ↦ h ⟨s, e⟩))
    exact fun x hx ↦ (Submodule.Quotient.mk_eq_zero D).mp (hz x hx)

/-- No off-diagonal functional survives exactly when the family separates labels. -/
theorem fixedDual_eq_diagonal_iff :
    fixedDual (action K t) = LinearMap.range (restrictDiagonal K I).dualMap ↔
      Function.Injective (fun i s ↦ t s i) := by
  rw [fixedDual_eq, LinearMap.range_dualMap_eq_dualAnnihilator_ker, Subspace.dualAnnihilator_inj]
  exact variations_eq_iff K t

/-- For single-label flips one may omit at most one label. -/
theorem flips_iff (p : ι → I) :
    fixedDual (action K (fun s ↦ SplitDiagonalAction.flip (p s))) =
      LinearMap.range (restrictDiagonal K I).dualMap ↔
      ∀ i j, (∀ s, i ≠ p s) → (∀ s, j ≠ p s) → i = j := by
  rw [fixedDual_eq_diagonal_iff]
  constructor
  · intro h i j hi hj
    apply h
    funext s
    simp [SplitDiagonalAction.flip, hi s, hj s]
  · intro h i j he
    by_contra hij
    apply hij
    apply h i j
    · intro s hs
      have e : SplitDiagonalAction.flip (p s) i = SplitDiagonalAction.flip (p s) j := congrFun he s
      rw [← hs] at e
      have e' := congrArg (fun u : ℚˣ ↦ (u : ℚ)) e
      norm_num [SplitDiagonalAction.flip, Ne.symm hij] at e'
    · intro s hs
      have e : SplitDiagonalAction.flip (p s) i = SplitDiagonalAction.flip (p s) j := congrFun he s
      rw [← hs] at e
      have e' := congrArg (fun u : ℚˣ ↦ (u : ℚ)) e
      norm_num [SplitDiagonalAction.flip, hij] at e'

end HodgeConjecture.SplitCommonFixed
