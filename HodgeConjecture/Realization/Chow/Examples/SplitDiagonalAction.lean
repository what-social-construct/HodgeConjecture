module

public import HodgeConjecture.Realization.Chow.Examples.SplitResidualProjector
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.Tactic.Ring

/-!
# Diagonal conjugation on finite split Chow correspondences

Push a family of nonzero rational coefficients along the scheme diagonal.
The resulting unit acts by conjugation for Chow convolution. Its weight
on the ordered point from i to j is the ratio of the target and source
coefficients. This action on the correspondence algebra makes sense for
the empty scheme too.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.SplitDiagonalAction

open SplitChowCorrespondence SplitChowDiagonal SplitResidualProbes

universe u

variable (K : Type u) [Field K] {I : Type u} [Fintype I] [DecidableEq I]

/-- Push the point coefficients along the diagonal. The inverse uses reciprocal coefficients. -/
def diagonalUnit : (I → ℚˣ) →* (EndAlgebra K I)ˣ :=
  (Units.map (diagonalAlgHom K I).toMonoidHom).comp
    (MulEquiv.piUnits (M := fun _ : I ↦ ℚ)).symm.toMonoidHom

theorem diagonalUnit_val (t : I → ℚˣ) :
    (diagonalUnit K t : EndAlgebra K I) = diagonalAlgHom K I (fun i ↦ (t i : ℚ)) := rfl

/-- The rational points of the split diagonal torus act by algebra automorphisms. -/
def conjugate : (I → ℚˣ) →* (EndAlgebra K I ≃ₐ[ℚ] EndAlgebra K I) :=
  (MulSemiringAction.toAlgAut (G := ConjAct (EndAlgebra K I)ˣ) (R := ℚ)
    (A := EndAlgebra K I)).comp (ConjAct.toConjAct.toMonoidHom.comp (diagonalUnit K))

theorem conjugate_apply (t : I → ℚˣ) (x : EndAlgebra K I) :
    conjugate K t x = ↑(diagonalUnit K t) * x * ↑(diagonalUnit K t)⁻¹ := rfl

theorem conjugate_entries (t : I → ℚˣ) (x : EndAlgebra K I) (i j : I) :
    matrixAlgEquiv K I (conjugate K t x) j i =
      ((t j : ℚ) / (t i : ℚ)) * matrixAlgEquiv K I x j i := by
  rw [conjugate_apply, ← map_inv, diagonalUnit_val, diagonalUnit_val,
    map_mul, map_mul, matrix_diagonalAlgHom, matrix_diagonalAlgHom,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.inv_apply,
    Units.val_inv_eq_inv_val, div_eq_mul_inv]
  ring

/-- Ordered point correspondences are eigenvectors for the diagonal action. -/
theorem conjugate_edge (t : I → ℚˣ) (i j : I) :
    conjugate K t (edge K i j) = ((t j : ℚ) / (t i : ℚ)) • edge K i j := by
  apply (matrixAlgEquiv K I).injective
  ext b a
  rw [conjugate_entries, map_smul, Matrix.smul_apply, smul_eq_mul, edge_entries]
  by_cases h : i = a ∧ j = b
  · obtain ⟨rfl,rfl⟩ := h
    rfl
  · rw [ite_eq_right h, mul_zero, mul_zero]

/-- The support of a fixed correspondence joins labels of equal weight. -/
theorem conjugate_eq_self_iff (t : I → ℚˣ) (x : EndAlgebra K I) :
    conjugate K t x = x ↔ ∀ i j : I, t j ≠ t i → matrixAlgEquiv K I x j i = 0 := by
  constructor
  · intro h i j hji
    by_contra hn
    have he := conjugate_entries K t x i j
    rw [h] at he
    exact hji (Units.ext ((div_eq_one_iff_eq (t i).ne_zero).mp ((mul_eq_right₀ hn).mp he.symm)))
  · intro h
    apply (matrixAlgEquiv K I).injective
    ext j i
    rw [conjugate_entries]
    by_cases hij : t j = t i
    · rw [hij, div_self (t i).ne_zero, one_mul]
    · rw [h i j hij, mul_zero]

/-- Flip the sign of one label, leaving all other coefficients unchanged. -/
def flip (s : I) : I → ℚˣ := fun i ↦ if i = s then -1 else 1

/-- The common fixed algebra is exactly the image of proper diagonal pushforward. -/
theorem fixed_iff (x : EndAlgebra K I) :
    (∀ t : I → ℚˣ, conjugate K t x = x) ↔ ∃ a : I → ℚ, diagonalAlgHom K I a = x := by
  constructor
  · intro h
    refine ⟨fun i ↦ matrixAlgEquiv K I x i i, ?_⟩
    apply (matrixAlgEquiv K I).injective
    ext j i
    rw [matrix_diagonalAlgHom, Matrix.diagonal_apply]
    by_cases hji : j = i
    · subst j
      rw [ite_eq_left rfl]
    · let t := flip j
      have ht : t j ≠ t i := by
        intro he
        have he' := congrArg (fun u : ℚˣ ↦ (u : ℚ)) he
        norm_num [t, flip, Ne.symm hji] at he'
      rw [ite_eq_right hji, (conjugate_eq_self_iff K t x).mp (h t) i j ht]
  · rintro ⟨a,rfl⟩ t
    apply (conjugate_eq_self_iff K t _).mpr
    intro i j ht
    rw [matrix_diagonalAlgHom, Matrix.diagonal_apply_ne _ (fun e ↦ ht (congrArg t e))]

/-- A diagonal unit acts trivially exactly when all its coefficients agree. -/
theorem conjugate_eq_one_iff (t : I → ℚˣ) :
    conjugate K t = 1 ↔ ∀ i j : I, t i = t j := by
  constructor
  · intro h i j
    by_contra hij
    have he : conjugate K t (edge K j i) = edge K j i := by rw [h, AlgEquiv.one_apply]
    have hz := (conjugate_eq_self_iff K t _).mp he j i hij
    simp only [edge_entries, and_self, ite_true, one_ne_zero] at hz
  · intro h
    apply AlgEquiv.ext
    intro x
    rw [AlgEquiv.one_apply, conjugate_eq_self_iff]
    exact fun i j hij ↦ (hij (h j i)).elim

theorem residual_stable (t : I → ℚˣ) (x : EndAlgebra K I) :
    conjugate K t x ∈ residual K I ↔ x ∈ residual K I := by
  rw [mem_residual_iff, mem_residual_iff]
  simp only [conjugate_entries, div_self (Units.ne_zero _), one_mul]

omit [Fintype I] in
private theorem flip_ratio {i j : I} (hji : j ≠ i) (s : I) :
    1 - (flip s j : ℚ) / (flip s i : ℚ) =
      (if i = s then 2 else 0) + (if j = s then 2 else 0) := by
  by_cases hi : i = s
  · subst s
    norm_num [flip, hji]
  · by_cases hj : j = s
    · subst s
      norm_num [flip, hi]
    · norm_num [flip, hi, hj]

/-- Each unequal ordered pair changes sign under precisely its two endpoint
flips. Summing the differences recovers four times the geometric projector,
even when there are no unequal pairs. -/
theorem sum_flip_differences (x : EndAlgebra K I) :
    ∑ s : I, (x - conjugate K (flip s) x) = (4 : ℚ) • residualProjection K I x := by
  apply (matrixAlgEquiv K I).injective
  ext j i
  simp only [map_sum, map_sub, map_smul, Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, conjugate_entries, residualProjection_entries]
  by_cases hji : j = i
  · subst j
    simp only [div_self (Units.ne_zero _), one_mul, sub_self, Finset.sum_const_zero, ite_true,
      mul_zero]
  · simp only [ite_eq_right hji, ← one_sub_mul, flip_ratio hji, ← Finset.sum_mul,
      Finset.sum_add_distrib, Fintype.sum_ite_eq]
    ring

/-- A residual class fixed by every single-label flip vanishes. -/
theorem residual_fixed_zero {x : EndAlgebra K I} (hx : x ∈ residual K I)
    (hf : ∀ s, conjugate K (flip s) x = x) : x = 0 := by
  have hr : residualProjection K I x = x := by
    rw [← range_residualProjection] at hx
    obtain ⟨y, rfl⟩ := hx
    exact DFunLike.congr_fun (show residualProjection K I * residualProjection K I =
      residualProjection K I from residualProjection_idempotent K I) y
  have h := sum_flip_differences K x
  simp only [hf, sub_self, Finset.sum_const_zero, hr] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (by norm_num)

end HodgeConjecture.SplitDiagonalAction

end
