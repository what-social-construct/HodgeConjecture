module

public import HodgeConjecture.Realization.Chow.Examples.SplitResidualProbes
import Mathlib.Tactic.Module

/-!
# Projecting onto selected signed lines of the split Chow algebra

On each unequal ordered pair retain the quadratic and cubic terms in
its reconstruction exactly when they belong to the specified subspace.
Diagonal terms are discarded. The selector acts only on the generators.
Its linear extension is a projector even for an arbitrary subspace.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.SplitResidualProbes

open SplitChowCorrespondence
open scoped Classical

universe u

variable (K : Type u) [Field K] {I : Type u} [Fintype I] [DecidableEq I]
    (U : Submodule ℚ (EndAlgebra K I))

/-- Decide which signed probes are retained before extending linearly. -/
def selectedProbe (x : EndAlgebra K I) : EndAlgebra K I :=
  if x ∈ U then x else 0

private theorem selectedProbe_neg (x : EndAlgebra K I) :
    selectedProbe K U (-x) = -selectedProbe K U x := by
  by_cases hx : x ∈ U <;> simp [selectedProbe, U.neg_mem_iff, hx]

/-- Sum the extracted ordered coefficients times the retained terms
of the edge reconstruction. This uses no ordering of the label set. -/
def signedProjection : Module.End ℚ (EndAlgebra K I) :=
  ∑ j : I, ∑ i : I, ((Matrix.entryLinearMap ℚ ℚ j i).comp
    (matrixAlgEquiv K I).toLinearEquiv.toLinearMap).smulRight
      (if i = j then 0 else (-1 / 2 : ℚ) •
        (selectedProbe K U (quadratic K i j) + selectedProbe K U (cubic K i j)))

private theorem signedProjection_entry (i j : I) :
    signedProjection K U (edge K i j) = if i = j then 0 else (-1 / 2 : ℚ) •
      (selectedProbe K U (quadratic K i j) + selectedProbe K U (cubic K i j)) := by
  simp only [signedProjection, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, AlgEquiv.toLinearEquiv_apply,
    Matrix.entryLinearMap_apply, edge_entries]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · rw [ite_eq_left (show i = i ∧ j = j from ⟨rfl, rfl⟩), one_smul]
    · intro a _ ha
      have hn : ¬(i = a ∧ j = j) := fun h ↦ ha h.1.symm
      rw [ite_eq_right hn, zero_smul]
    · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hn : ¬(i = a ∧ j = b) := fun h ↦ hb h.2.symm
    rw [ite_eq_right hn, zero_smul]
  · simp

theorem signedProjection_diagonal (i : I) : signedProjection K U (edge K i i) = 0 := by
  rw [signedProjection_entry, ite_eq_left rfl]

theorem signedProjection_edge {i j : I} (hij : i ≠ j) :
    signedProjection K U (edge K i j) = (-1 / 2 : ℚ) •
      (selectedProbe K U (quadratic K i j) + selectedProbe K U (cubic K i j)) := by
  rw [signedProjection_entry, ite_eq_right hij]

private theorem signedProjection_reverse {i j : I} (hij : i ≠ j) :
    signedProjection K U (edge K j i) = (-1 / 2 : ℚ) •
      (selectedProbe K U (quadratic K i j) + -selectedProbe K U (cubic K i j)) := by
  have hq : quadratic K j i = quadratic K i j := by
    rw [quadratic_eq K hij.symm, quadratic_eq K hij, add_comm]
  have hc : cubic K j i = -cubic K i j := by
    rw [cubic_eq K hij.symm, cubic_eq K hij, neg_sub]
  rw [signedProjection_edge K U hij.symm, hq, hc, selectedProbe_neg]

theorem signedProjection_quadratic {i j : I} (hij : i ≠ j) :
    signedProjection K U (quadratic K i j) = selectedProbe K U (quadratic K i j) := by
  conv_lhs => rw [quadratic_eq K hij, map_neg, map_add, signedProjection_edge K U hij,
    signedProjection_reverse K U hij]
  module

theorem signedProjection_cubic {i j : I} (hij : i ≠ j) :
    signedProjection K U (cubic K i j) = selectedProbe K U (cubic K i j) := by
  conv_lhs => rw [cubic_eq K hij, map_sub, signedProjection_reverse K U hij,
    signedProjection_edge K U hij]
  module

private theorem signedProjection_mem (x : EndAlgebra K I) :
    signedProjection K U x ∈ Submodule.span ℚ (generators K I ∩ (U : Set _)) := by
  let S := Submodule.span ℚ (generators K I ∩ (U : Set _))
  have hs (p : EndAlgebra K I) (hp : p ∈ generators K I) : selectedProbe K U p ∈ S := by
    unfold selectedProbe
    split
    · exact Submodule.subset_span ⟨hp, by assumption⟩
    · exact S.zero_mem
  rw [expand_edges K x, map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  apply Submodule.smul_mem
  by_cases hij : i = j
  · subst j
    rw [signedProjection_diagonal]
    exact S.zero_mem
  rw [signedProjection_edge K U hij]
  exact S.smul_mem _ (S.add_mem (hs _ ⟨i, j, hij, .inl rfl⟩) (hs _ ⟨i, j, hij, .inr rfl⟩))

private theorem signedProjection_fixed {x : EndAlgebra K I}
    (hx : x ∈ Submodule.span ℚ (generators K I ∩ (U : Set _))) :
    signedProjection K U x = x := by
  have h : Submodule.span ℚ (generators K I ∩ (U : Set _)) ≤
      LinearMap.ker (signedProjection K U - 1) := by
    apply Submodule.span_le.mpr
    rintro p ⟨⟨i, j, hij, hp⟩, hu⟩
    change p ∈ LinearMap.ker (signedProjection K U - 1)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
    change p ∈ U at hu
    rcases hp with rfl | rfl
    · rw [signedProjection_quadratic K U hij, selectedProbe, ite_eq_left hu]
    · rw [signedProjection_cubic K U hij, selectedProbe, ite_eq_left hu]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (h hx))

theorem range_signedProjection :
    LinearMap.range (signedProjection K U) = Submodule.span ℚ (generators K I ∩ (U : Set _)) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact signedProjection_mem K U x
  · exact fun x hx ↦ ⟨x, signedProjection_fixed K U hx⟩

theorem signedProjection_idempotent : IsIdempotentElem (signedProjection K U) :=
  LinearMap.ext fun x ↦ signedProjection_fixed K U (signedProjection_mem K U x)

end HodgeConjecture.SplitResidualProbes
