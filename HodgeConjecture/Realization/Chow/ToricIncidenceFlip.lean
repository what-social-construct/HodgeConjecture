module

public import HodgeConjecture.Realization.Chow.ToricAlgebraicStability
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-label reflections on the split pair scheme

The intersection square of a difference probe records exactly the
ordered pairs with one endpoint at the given label. Its diagonal
pushforward is a Chow idempotent. Reflection in this projector is the
single-label flip. With three labels it already distinguishes two lines
of the same reversal sign.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ToricTransport

open SplitChowCorrespondence SplitChowDiagonal SplitResidualProbes
open SplitZeroCycles SplitChowTranspose SplitDiagonalAction

universe u

variable (K : Type u) [Field K] {I : Type u} [Fintype I] [DecidableEq I]

/-- Diagonal pushforward from the pair scheme of the self-intersection
of the difference of the two point pullbacks. -/
def incidenceProjector (t : I) : EndAlgebra K (I × I) :=
  extendDiagonal K (I × I) (quadratic K t t)

theorem action_incidenceProjector (t : I) (x : EndAlgebra K I) :
    action K (incidenceProjector K t) x = meet K (quadratic K t t) x := by
  apply (chowCoordinates K (I × I) ℚ).injective
  funext p
  rw [chowCoordinates_action]
  change (matrixAlgEquiv K (I × I) (incidenceProjector K t)).mulVec
    (chowCoordinates K (I × I) ℚ x) p = _
  rw [incidenceProjector, extendDiagonal_eq, matrix_diagonalLinear, Matrix.mulVec_diagonal]
  exact (chowCoordinates_intersection K ℚ (quadratic K t t) x p).symm

theorem incidence_entries (t : I) (x : EndAlgebra K I) (i j : I) :
    matrixAlgEquiv K I (action K (incidenceProjector K t) x) j i =
      if (i = t ∧ j ≠ t) ∨ (j = t ∧ i ≠ t) then matrixAlgEquiv K I x j i else 0 := by
  rw [action_incidenceProjector, meet_entries, quadratic, meet_entries, probe_entries]
  by_cases hi : i = t <;> by_cases hj : j = t <;>
    simp [hi, hj, eq_comm (a := t) (b := i), eq_comm (a := t) (b := j)]

theorem incidenceProjector_idempotent (t : I) : IsIdempotentElem (incidenceProjector K t) := by
  apply (pairActionEquiv K I).injective
  rw [map_mul]
  apply LinearMap.ext
  intro x
  simp only [Module.End.mul_apply, pairActionEquiv_apply]
  apply (matrixAlgEquiv K I).injective
  ext j i
  rw [incidence_entries, incidence_entries]
  split <;> rfl

def flipCorrespondence (t : I) : EndAlgebra K (I × I) :=
  1 - (2 : ℚ) • incidenceProjector K t

theorem flipCorrespondence_sq (t : I) : flipCorrespondence K t ^ 2 = 1 := by
  have h : incidenceProjector K t * incidenceProjector K t = incidenceProjector K t :=
    incidenceProjector_idempotent K t
  rw [flipCorrespondence, pow_two, sub_mul, one_mul, mul_sub, mul_one,
    smul_mul_assoc, mul_smul_comm, h]
  module

theorem action_flipCorrespondence (t : I) (x : EndAlgebra K I) :
    action K (flipCorrespondence K t) x = flipMap K t x := by
  rw [← pairActionEquiv_apply, flipCorrespondence, map_sub, map_one, map_smul,
    LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply, pairActionEquiv_apply]
  change _ = conjugate K (SplitDiagonalAction.flip t) x
  apply (matrixAlgEquiv K I).injective
  ext j i
  rw [map_sub, Matrix.sub_apply, map_smul, Matrix.smul_apply, smul_eq_mul,
    incidence_entries, conjugate_entries]
  by_cases hi : i = t <;> by_cases hj : j = t <;>
    norm_num [hi, hj, SplitDiagonalAction.flip] <;> ring

theorem flipMap_reverse (t : I) (x : EndAlgebra K I) :
    flipMap K t (reverseMap K x) = reverseMap K (flipMap K t x) := by
  change conjugate K (SplitDiagonalAction.flip t) _ =
    reverseMap K (conjugate K (SplitDiagonalAction.flip t) x)
  apply (matrixAlgEquiv K I).injective
  ext j i
  rw [conjugate_entries, reverse_entries, reverse_entries, conjugate_entries]
  by_cases hi : i = t <;> by_cases hj : j = t <;>
    norm_num [SplitDiagonalAction.flip, hi, hj]

theorem pairExchange_flipCorrespondence (t : I) :
    pairExchange K (flipCorrespondence K t) = flipCorrespondence K t := by
  rw [pairExchange_fixed_iff]
  simp only [action_flipCorrespondence, flipMap_reverse, implies_true]

/-- Both signs of reversal have the same flip weight on each unordered pair. -/
theorem flip_signed_pair (t : I) {i j : I} (hij : i ≠ j) :
    let s : ℚ := if i = t ∨ j = t then -1 else 1
    flipMap K t (quadratic K i j) = s • quadratic K i j ∧
    flipMap K t (cubic K i j) = s • cubic K i j := by
  intro s
  have he : flipMap K t (edge K i j) = s • edge K i j ∧
      flipMap K t (edge K j i) = s • edge K j i := by
    change conjugate K (SplitDiagonalAction.flip t) _ = _ ∧
      conjugate K (SplitDiagonalAction.flip t) _ = _
    rw [conjugate_edge, conjugate_edge]
    by_cases hi : i = t
    · subst t
      simp [s, SplitDiagonalAction.flip, hij.symm]
    by_cases hj : j = t
    · subst t
      simp [s, SplitDiagonalAction.flip, hij]
    simp [s, SplitDiagonalAction.flip, hi, hj]
  rw [quadratic_eq K hij, cubic_eq K hij, map_neg, map_add, map_sub,
    he.1, he.2, smul_neg, smul_add, smul_sub]
  exact ⟨rfl,rfl⟩

/-- Two surviving symmetric lines with opposite incidence exclude
every linear combination of identity and reversal, even after applying
a comparison such as the quotient by the algebraic image. -/
theorem flip_not_in_exchange_span {H : Type*} [AddCommGroup H] [Module ℚ H]
    (U : Submodule ℚ (EndAlgebra K I)) (L : EndAlgebra K I →ₗ[ℚ] H)
    {i j k : I} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (uij : quadratic K i j ∈ U) (ujk : quadratic K j k ∈ U)
    (nij : L (quadratic K i j) ≠ 0) (njk : L (quadratic K j k) ≠ 0) :
    ¬ ∃ a b : ℚ, ∀ x ∈ U, L (flipMap K i x) = a • L x + b • L (reverseMap K x) := by
  rintro ⟨a,b,h⟩
  have h₁ := h _ uij
  have h₂ := h _ ujk
  rw [(flip_signed_pair K i hij).1, map_smul, reverse_quadratic K hij,
    ← add_smul, smul_left_inj nij, ite_eq_left (.inl rfl)] at h₁
  rw [(flip_signed_pair K i hjk).1, map_smul, reverse_quadratic K hjk,
    ← add_smul, smul_left_inj njk, ite_eq_right (not_or.mpr ⟨hij.symm,hki⟩)] at h₂
  exact (by norm_num : (-1 : ℚ) ≠ 1) (h₁.trans h₂.symm)

theorem flip_not_scalar {i j k : I} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    ¬ ∃ a : ℚ, ∀ x ∈ residual K I, flipMap K i x = a • x := by
  have nz {s t : I} (hst : s ≠ t) : quadratic K s t ≠ 0 := by
    intro hz
    have h := symmetricReading_quadratic K hst
    rw [hz, map_zero] at h
    exact zero_ne_one h
  rintro ⟨a,ha⟩
  apply flip_not_in_exchange_span K (residual K I) LinearMap.id hij hjk hki
    (meet_mem_residual K (probe_mem_residual K i) _)
    (meet_mem_residual K (probe_mem_residual K j) _) (nz hij) (nz hjk)
  exact ⟨a,0,fun x hx ↦ by rw [zero_smul, add_zero]; exact ha x hx⟩

end HodgeConjecture.ToricTransport
