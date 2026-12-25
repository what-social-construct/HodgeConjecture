module

public import HodgeConjecture.Realization.Chow.Examples.SplitTranspose
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Signed Chow probes in a stable residual subspace

Two flip differences isolate an unordered pair of labels. Transpose
then separates its two signs. A stable subspace is therefore generated
by the signed probes that themselves belong to the subspace.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.SplitResidualProbes

open SplitChowCorrespondence SplitDiagonalAction SplitChowTranspose

universe u

variable (K : Type u) [Field K] {I : Type u} [Fintype I] [DecidableEq I]

private theorem double_difference (x : EndAlgebra K I) {i j : I} (hij : i ≠ j) :
    let y := x - conjugate K (SplitDiagonalAction.flip j) x
    y - conjugate K (SplitDiagonalAction.flip i) y =
      (4 : ℚ) • (matrixAlgEquiv K I x j i • edge K i j +
        matrixAlgEquiv K I x i j • edge K j i) := by
  dsimp only
  apply (matrixAlgEquiv K I).injective
  ext t s
  simp only [map_sub, Matrix.sub_apply, conjugate_entries, map_smul, Matrix.smul_apply,
    smul_eq_mul, map_add, Matrix.add_apply, edge_entries]
  by_cases h : i = s ∧ j = t
  · obtain ⟨rfl, rfl⟩ := h
    simp [SplitDiagonalAction.flip, hij, hij.symm]
    ring
  by_cases h' : j = s ∧ i = t
  · obtain ⟨rfl, rfl⟩ := h'
    simp [SplitDiagonalAction.flip, hij, hij.symm]
    ring
  rw [ite_eq_right h, ite_eq_right h', mul_zero, mul_zero, add_zero, mul_zero]
  by_cases hi : s = i ∨ t = i
  · have hsj : s ≠ j := by
      rintro rfl
      exact h' ⟨rfl, (hi.resolve_left hij.symm).symm⟩
    have htj : t ≠ j := by
      rintro rfl
      exact h ⟨(hi.resolve_right hij.symm).symm, rfl⟩
    simp [SplitDiagonalAction.flip, hsj, htj]
  · rw [not_or] at hi
    simp [SplitDiagonalAction.flip, hi.1, hi.2]

variable {W : Type*} [AddCommGroup W] [Module ℚ W] (q : EndAlgebra K I →ₗ[ℚ] W)
  {U : Submodule ℚ (EndAlgebra K I)} (hu : U ≤ residual K I)
  (hf : ∀ t : I, ∀ x ∈ U, conjugate K (SplitDiagonalAction.flip t) x ∈ U)
  (ht : ∀ x ∈ U, reverseMap K x ∈ U)

include hu hf ht in
/-- No stability of an ambient realization or of a choice of section
is needed. Stability of the selected residual subspace suffices. -/
theorem stable_eq_span :
    U = Submodule.span ℚ (generators K I ∩ (U : Set _)) := by
  let S := Submodule.span ℚ (generators K I ∩ (U : Set _))
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ hx ↦ hx.2)
  intro x hx
  have lift (a : ℚ) {p : EndAlgebra K I} (hp : p ∈ generators K I)
      (ha : a • p ∈ U) : a • p ∈ S := by
    by_cases h : a = 0
    · rw [h, zero_smul]
      exact S.zero_mem
    exact S.smul_mem _ (Submodule.subset_span ⟨hp, (U.smul_mem_iff h).mp ha⟩)
  have pair (i j : I) :
      matrixAlgEquiv K I x j i • edge K i j + matrixAlgEquiv K I x i j • edge K j i ∈ S := by
    by_cases hij : i = j
    · subst j
      rw [(mem_residual_iff K x).mp (hu hx), zero_smul, add_zero]
      exact S.zero_mem
    let a := matrixAlgEquiv K I x j i
    let b := matrixAlgEquiv K I x i j
    let z := a • edge K i j + b • edge K j i
    have hz : z ∈ U := by
      have hy := U.sub_mem hx (hf j x hx)
      have hd := U.sub_mem hy (hf i _ hy)
      rw [double_difference K x hij] at hd
      exact (U.smul_mem_iff (by norm_num : (4 : ℚ) ≠ 0)).mp hd
    have hplus : z + reverseMap K z ∈ S := by
      have e : z + reverseMap K z = (-(a + b)) • quadratic K i j := by
        simp only [z, quadratic_eq K hij, map_add, map_smul, reverse_edge]
        module
      rw [e]
      exact lift _ ⟨i, j, hij, .inl rfl⟩ (e ▸ U.add_mem hz (ht z hz))
    have hminus : z - reverseMap K z ∈ S := by
      have e : z - reverseMap K z = (b - a) • cubic K i j := by
        simp only [z, cubic_eq K hij, map_add, map_smul, reverse_edge]
        module
      rw [e]
      exact lift _ ⟨i, j, hij, .inr rfl⟩ (e ▸ U.sub_mem hz (ht z hz))
    change z ∈ S
    apply (S.smul_mem_iff (by norm_num : (2 : ℚ) ≠ 0)).mp
    rw [show (2 : ℚ) • z = z + reverseMap K z + (z - reverseMap K z) by module]
    exact S.add_mem hplus hminus
  change x ∈ S
  apply (S.smul_mem_iff (by norm_num : (2 : ℚ) ≠ 0)).mp
  have hsum : (∑ j, ∑ i, (matrixAlgEquiv K I x j i • edge K i j +
      matrixAlgEquiv K I x i j • edge K j i)) ∈ S :=
    S.sum_mem fun j _ ↦ S.sum_mem fun i _ ↦ pair i j
  simp only [Finset.sum_add_distrib] at hsum
  rw [Finset.sum_comm (f := fun j i ↦ matrixAlgEquiv K I x i j • edge K j i),
    ← expand_edges K x, ← two_smul ℚ x] at hsum
  exact hsum

include hu hf ht in
/-- Test only the two signs whose images satisfy the chosen restriction. -/
theorem vanishes_on_stable_iff :
    (∀ x ∈ U, q x = 0) ↔ ∀ i j : I, i ≠ j →
      (quadratic K i j ∈ U → q (quadratic K i j) = 0) ∧
      (cubic K i j ∈ U → q (cubic K i j) = 0) := by
  refine ⟨fun h i j _ ↦ ⟨h _, h _⟩, fun h ↦ ?_⟩
  change U ≤ LinearMap.ker q
  conv_lhs => rw [stable_eq_span K hu hf ht]
  apply Submodule.span_le.mpr
  rintro x ⟨⟨i, j, hij, rfl | rfl⟩, hx⟩
  · exact (h i j hij).1 hx
  · exact (h i j hij).2 hx

end HodgeConjecture.SplitResidualProbes
