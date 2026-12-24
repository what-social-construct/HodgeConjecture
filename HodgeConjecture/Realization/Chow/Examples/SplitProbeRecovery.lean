module

public import HodgeConjecture.Realization.Chow.Examples.SplitProbeConvolution
public import HodgeConjecture.Realization.Chow.Examples.SplitProbeDegree
public import HodgeConjecture.Realization.Chow.Examples.SplitResidualProjector
import Mathlib.Tactic.Ring

/-!
# Recovering a prescribed residual by quadratic convolution

Write W₂ for the span of words of length at most two in the differences
of the two pullbacks, including the convolution unit. Away from two
sheets, W₂ consists exactly of the correspondences whose incident sums
are constant. Subtracting half the incident sums along the diagonal
therefore gives a canonical lift of any residual class into W₂.
This diagonal correction matters even for a single directed edge.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.SplitResidualProbes

open SplitChowCorrespondence SplitChowDiagonal

universe u

variable (K : Type u) [Field K] (I : Type u) [Fintype I] [DecidableEq I]

/-- Change only the diagonal so that every input-plus-output sum is zero. -/
def balance : Module.End ℚ (EndAlgebra K I) :=
  1 - (1 / 2 : ℚ) • ((diagonalLinear K I).comp (LinearMap.pi (incidence K)))

variable {I}

local notation "W₂" => Submodule.span ℚ (wordsTwo K I)
local notation "n" => (Fintype.card I : ℚ)

theorem balance_apply (x : EndAlgebra K I) :
    balance K I x = x - (1 / 2 : ℚ) • diagonalLinear K I (fun i ↦ incidence K i x) :=
  rfl

theorem balance_entries (x : EndAlgebra K I) (s t : I) :
    matrixAlgEquiv K I (balance K I x) t s =
      matrixAlgEquiv K I x t s - (1 / 2 : ℚ) * (if t = s then incidence K t x else 0) := by
  rw [balance_apply, map_sub, Matrix.sub_apply, map_smul, Matrix.smul_apply, smul_eq_mul,
    matrix_diagonalLinear, Matrix.diagonal_apply]

theorem incidence_balance (x : EndAlgebra K I) (i : I) : incidence K i (balance K I x) = 0 := by
  rw [incidence_apply]
  simp only [balance_entries, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, incidence_apply]
  ring

theorem residualProjection_balance (x : EndAlgebra K I) :
    residualProjection K I (balance K I x) = residualProjection K I x := by
  apply (matrixAlgEquiv K I).injective
  ext t s
  rw [residualProjection_entries, residualProjection_entries, balance_entries]
  split <;> simp

/-- On an individual ordered pair, the correction subtracts one half
of each endpoint loop. This vanishes on loops themselves. -/
theorem balance_edge (i j : I) :
    balance K I (edge K i j) =
      edge K i j - (1 / 2 : ℚ) • (edge K i i + edge K j j) := by
  apply (matrixAlgEquiv K I).injective
  ext t s
  simp only [balance_entries, map_sub, Matrix.sub_apply, map_smul, Matrix.smul_apply,
    smul_eq_mul, map_add, Matrix.add_apply, incidence_edge, edge_entries]
  by_cases h : t = s
  · subst s
    simp [add_comm]
  · have hne (k : I) : ¬ (k = s ∧ k = t) := fun p ↦ h (p.2.symm.trans p.1)
    simp [h, hne]

/-- Formula for the zero-incidence lift. The diagonal case also holds. -/
theorem balance_edge_formula (i j : I) :
    (2 * n) • balance K I (edge K i j) =
      probe K i * probe K i + probe K j * probe K j +
        (probe K i - probe K j) + (2 - 2 * (if j = i then (1 : ℚ) else 0)) • allPairs K I -
        (2 : ℚ) • (probe K j * probe K i) := by
  rw [balance_edge]
  apply (matrixAlgEquiv K I).injective
  ext t s
  simp only [map_smul, map_sub, map_add, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.add_apply, smul_eq_mul, edge_entries, allPairs_entries, probe_mul_entries,
    probe_entries, ite_true]
  ring

private theorem unit_mem_wordsTwo : (1 : EndAlgebra K I) ∈ W₂ :=
  Submodule.subset_span (Or.inl rfl)

/-- Only the diagonal coefficients are changed. No chosen base sheet is needed. -/
theorem balance_mem_wordsTwo (h : Fintype.card I ≠ 2) (x : EndAlgebra K I) :
    balance K I x ∈ W₂ := by
  have hp (i : I) : probe K i ∈ W₂ :=
    Submodule.subset_span (Or.inr (Or.inl ⟨i,rfl⟩))
  have hq (i j : I) : probe K i * probe K j ∈ W₂ :=
    Submodule.subset_span (Or.inr (Or.inr ⟨i,j,rfl⟩))
  have ha : allPairs K I ∈ W₂ :=
    image_allPairs_mem K h W₂ LinearMap.id (unit_mem_wordsTwo K) fun i ↦ hq i i
  rw [expand_edges K x]
  simp only [map_sum, map_smul]
  refine (W₂).sum_mem fun j _ ↦ (W₂).sum_mem fun i _ ↦ (W₂).smul_mem _ ?_
  let _ : Nonempty I := ⟨i⟩
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply ((W₂).smul_mem_iff (mul_ne_zero (by decide : (2 : ℚ) ≠ 0) hn)).mp
  rw [balance_edge_formula]
  exact (W₂).sub_mem ((W₂).add_mem
    ((W₂).add_mem ((W₂).add_mem (hq i i) (hq j j)) ((W₂).sub_mem (hp i) (hp j))) ((W₂).smul_mem _ ha))
    ((W₂).smul_mem _ (hq j i))

/-- A constant incidence means the correction is a multiple of the unit. -/
private theorem balance_of_constant {x : EndAlgebra K I} {c : ℚ}
    (h : ∀ i, incidence K i x = c) :
    balance K I x = x - (c / 2) • (1 : EndAlgebra K I) := by
  apply (matrixAlgEquiv K I).injective
  ext t s
  rw [balance_entries, h, map_sub, Matrix.sub_apply, map_smul, Matrix.smul_apply,
    smul_eq_mul, map_one, Matrix.one_apply]
  split <;> ring

/-- Constant incidence is the only obstruction to a quadratic convolution
expression when the number of sheets differs from two. -/
theorem mem_wordsTwo_iff (h : Fintype.card I ≠ 2) (x : EndAlgebra K I) :
    x ∈ W₂ ↔ ∀ i j, incidence K i x = incidence K j x := by
  refine ⟨fun hx ↦ incidence_eq_of_mem_wordsTwo K hx, fun hx ↦ ?_⟩
  obtain ⟨c,hc⟩ : ∃ c : ℚ, ∀ i, incidence K i x = c := by
    cases isEmpty_or_nonempty I with
    | inl _ => exact ⟨0,fun i ↦ isEmptyElim i⟩
    | inr hI => exact ⟨_, fun i ↦ hx i hI.some⟩
  have hb := balance_mem_wordsTwo K h x
  rw [balance_of_constant K hc] at hb
  exact ((W₂).sub_mem_iff_left ((W₂).smul_mem (c / 2) (unit_mem_wordsTwo K))).mp hb

/-- Zero incidence uniquely normalizes a lift of the off-diagonal part.
This uniqueness holds even on two sheets. -/
theorem balance_unique (x y : EndAlgebra K I) :
    y = balance K I x ↔
      residualProjection K I y = residualProjection K I x ∧ ∀ i, incidence K i y = 0 := by
  refine ⟨by rintro rfl; exact ⟨residualProjection_balance K x, incidence_balance K x⟩, ?_⟩
  rintro ⟨he,hi⟩
  have hz : residualProjection K I (y - balance K I x) = 0 := by
    rw [map_sub, residualProjection_balance, he, sub_self]
  have hd : y - balance K I x = diagonalProjection K I (y - balance K I x) :=
    sub_eq_zero.mp hz
  have hv (i : I) : incidence K i (y - balance K I x) = 0 := by
    rw [map_sub, hi, incidence_balance, sub_self]
  rw [← sub_eq_zero]
  generalize y - balance K I x = z at hd hv ⊢
  apply (matrixAlgEquiv K I).injective
  ext t s
  rw [hd, diagonalProjection_entries, map_zero, Matrix.zero_apply]
  split
  · subst s
    have h := hv t
    rw [hd, incidence_apply] at h
    simp only [diagonalProjection_entries, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, ← two_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by decide)
  · rfl

/-- Every prescribed residual is realized by projecting a quadratic
convolution combination. -/
theorem map_wordsTwo_of_card_ne_two (h : Fintype.card I ≠ 2) :
    (W₂).map (residualProjection K I) = residual K I := by
  rw [← range_residualProjection]
  refine le_antisymm (LinearMap.map_le_range) ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨balance K I x, balance_mem_wordsTwo K h x, residualProjection_balance K x⟩

/-- On two sheets even unrestricted convolution produces only the
alternating line after projection. -/
theorem map_wordsTwo_pair {i j : I} (hij : i ≠ j)
    (hI : Finset.univ = ({i,j} : Finset I)) :
    (W₂).map (residualProjection K I) = Submodule.span ℚ {probe K i} := by
  let A := Algebra.adjoin ℚ (Set.range (probe K (I := I)))
  have hp (s : I) : probe K s ∈ A := Algebra.subset_adjoin ⟨s,rfl⟩
  have hle : W₂ ≤ A.toSubmodule := by
    refine Submodule.span_le.mpr ?_
    rintro _ (rfl | ⟨s,rfl⟩ | ⟨s,t,rfl⟩)
    · exact A.one_mem
    · exact hp s
    · exact A.mul_mem (hp s) (hp t)
  have hfix : residualProjection K I (probe K i) = probe K i := by
    rw [← LinearMap.IsIdempotentElem.mem_range_iff (residualProjection_idempotent K I),
      range_residualProjection]
    exact probe_mem_residual K i
  have hz : residualProjection K I 1 = 0 :=
    (residualProjection_zero_iff K 1).mpr fun _ ↦ Commute.one_left _
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨a,b,rfl⟩ := (mem_adjoin_probes_pair_iff K hij hI x).mp (hle hx)
    rw [map_add, map_smul, map_smul, hz, smul_zero, zero_add, hfix]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · exact ⟨probe K i, Submodule.subset_span (Or.inr (Or.inl ⟨i,rfl⟩)), hfix⟩

theorem map_wordsTwo_eq_residual_iff :
    (W₂).map (residualProjection K I) = residual K I ↔ Fintype.card I ≠ 2 := by
  refine ⟨fun he h ↦ ?_, map_wordsTwo_of_card_ne_two K⟩
  obtain ⟨i,j,hij,hI⟩ := Finset.card_eq_two.mp (show (Finset.univ : Finset I).card = 2 from h)
  rw [map_wordsTwo_pair K hij hI] at he
  have hmem : edge K i j ∈ residual K I := by
    rw [mem_residual_iff]
    intro t
    rw [edge_entries]
    exact ite_eq_right fun v ↦ hij (v.1.trans v.2.symm)
  rw [← he, Submodule.mem_span_singleton] at hmem
  obtain ⟨b,hb⟩ := hmem
  have hz := congrArg (incidence K i) hb
  rw [map_smul, incidence_probe, smul_zero, incidence_edge] at hz
  simp [hij.symm] at hz

theorem adjoin_probes_eq_top_iff :
    Algebra.adjoin ℚ (Set.range (probe K (I := I))) = ⊤ ↔ Fintype.card I ≠ 2 :=
  ⟨fun he h ↦ (adjoin_probes_lt_top_of_card_two K h).ne he, adjoin_probes_eq_top K⟩

/-- For a residual input, balancing gives the unique zero-incidence
representative among the short words. -/
theorem residual_lift (h : Fintype.card I ≠ 2) {x : EndAlgebra K I} (hx : x ∈ residual K I) :
    ∃! y : EndAlgebra K I, y ∈ W₂ ∧ residualProjection K I y = x ∧
      ∀ i, incidence K i y = 0 := by
  have hfix : residualProjection K I x = x := by
    rw [← LinearMap.IsIdempotentElem.mem_range_iff (residualProjection_idempotent K I),
      range_residualProjection]
    exact hx
  exact ⟨balance K I x, ⟨balance_mem_wordsTwo K h x,
    (residualProjection_balance K x).trans hfix, incidence_balance K x⟩,
    fun y hy ↦ (balance_unique K x y).mpr ⟨hy.2.1.trans hfix.symm, hy.2.2⟩⟩

/-- Testing two linear operators on the residuals of words of length at
most two detects their agreement on every residual class. -/
theorem agree_on_residual_iff (h : Fintype.card I ≠ 2)
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f g : EndAlgebra K I →ₗ[ℚ] V) :
    (∀ x ∈ residual K I, f x = g x) ↔
      ∀ x ∈ wordsTwo K I, f (residualProjection K I x) = g (residualProjection K I x) := by
  rw [← map_wordsTwo_of_card_ne_two K h, Submodule.map_span]
  constructor
  · exact fun H x hx ↦ H _ (Submodule.subset_span (Set.mem_image_of_mem _ hx))
  · intro H
    have hle : Submodule.span ℚ (residualProjection K I '' wordsTwo K I) ≤
        LinearMap.ker (f - g) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x,hx,rfl⟩
      exact sub_eq_zero.mpr (H x hx)
    exact fun x hx ↦ sub_eq_zero.mp (hle hx)

end HodgeConjecture.SplitResidualProbes

end
