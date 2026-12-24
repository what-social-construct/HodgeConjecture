module

public import GaloisObstructionTheory.Hodge.Collision.IdempotentComparison
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The residual unit before choosing a basis or a graph test

Take the unit of the second factor of the Galois collision decomposition.
Its action keeps the entire residual quotient. For the two real embeddings
of the complex numbers, multiplying by the left imaginary unit gives
opposite values on the two unequal ordered pairs.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace HodgeConjecture.GaloisResidual

open CollisionIdeals
open scoped TensorProduct CollisionIdeals

universe u v

section Intrinsic

variable (K L : Type u) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

local notation "Φ" => finiteSeparableCollisionProductEquiv K L
local notation "q" => Ideal.Quotient.mkₐ L (collisionOffDiagonalIdeal K L)

/-- Extension by zero of the unit of the residual quotient. -/
def residualUnit : CollisionAlgebra K L := (Φ).symm (0, 1)

theorem residual_coordinates : Φ (residualUnit K L) = (0, 1) :=
  (Φ).apply_symm_apply _

theorem residual_eq : residualUnit K L = 1 - finiteSeparableDiagonalIdempotent K L := by
  apply (Φ).injective
  rw [residual_coordinates, map_sub, map_one, finiteSeparableCollisionProductEquiv_diagonalIdempotent]
  exact Prod.ext (sub_self (1 : L)).symm (sub_zero _).symm

theorem residual_idempotent : IsIdempotentElem (residualUnit K L) := by
  rw [residual_eq]
  exact (finiteSeparableDiagonalIdempotent_isIdempotent K L).one_sub

/-- Multiplication by the residual unit commutes with projection to the residual factor. -/
theorem residual_action (z : CollisionAlgebra K L) :
    Φ (residualUnit K L * z) = (0, q z) := by
  rw [map_mul, residual_coordinates]
  exact Prod.ext (zero_mul _) (one_mul _)

theorem residual_mul_zero_iff (z : CollisionAlgebra K L) :
    residualUnit K L * z = 0 ↔ q z = 0 := by
  rw [← (Φ).injective.eq_iff, residual_action, map_zero]
  exact ⟨fun h ↦ congrArg Prod.snd h, fun h ↦ Prod.ext rfl h⟩

variable (N : Type v) [Field N] [Algebra K N]

open Classical in
theorem eval_residual (i j : L →ₐ[K] N) :
    collisionPairEvaluation i j (residualUnit K L) = if i = j then 0 else 1 := by
  rw [residual_eq, map_sub, map_one, collisionPairEvaluation_diagonalIdempotent]
  split <;> simp

theorem galois_residual [FiniteDimensional K N] [IsGalois K N] (ι : L →ₐ[K] N) :
    galoisPairEvaluationEquiv K L N ι (residualUnit K L) = 1 - galoisDiagonalIndicator K L N := by
  rw [residual_eq, galoisPairEvaluationEquiv_residualIdempotent]

end Intrinsic

abbrev Tensor := CollisionAlgebra ℝ ℂ

def e : Tensor := finiteSeparableDiagonalIdempotent ℝ ℂ
def r : Tensor := residualUnit ℝ ℂ
def a : Tensor := Complex.I • r

def sheet : Bool → (ℂ →ₐ[ℝ] ℂ)
  | false => AlgHom.id ℝ ℂ
  | true => Complex.conjAe.toAlgHom

theorem sheet_injective : Function.Injective sheet := by
  intro i j h
  have hi := congrArg (fun f : ℂ →ₐ[ℝ] ℂ ↦ (f Complex.I).im) h
  cases i <;> cases j <;> simp [sheet, Complex.conjAe_coe] at hi ⊢
  · exact (lt_trans neg_one_lt_zero zero_lt_one).ne hi.symm
  · exact (lt_trans neg_one_lt_zero zero_lt_one).ne hi

theorem sheet_surjective : Function.Surjective sheet := by
  intro f
  rcases Complex.real_algHom_eq_id_or_conj f with h | h
  · exact ⟨false, h.symm⟩
  · exact ⟨true, h.symm⟩

theorem eval_e (i j : Bool) :
    collisionPairEvaluation (sheet i) (sheet j) e = if i = j then 1 else 0 := by
  rw [e, collisionPairEvaluation_diagonalIdempotent]
  simp only [sheet_injective.eq_iff]

theorem eval_r (i j : Bool) :
    collisionPairEvaluation (sheet i) (sheet j) r = if i = j then 0 else 1 := by
  rw [r, eval_residual]
  simp only [sheet_injective.eq_iff]

theorem eval_left_smul (i j : Bool) (c : ℂ) (x : Tensor) :
    collisionPairEvaluation (sheet i) (sheet j) (c • x) =
      sheet i c * collisionPairEvaluation (sheet i) (sheet j) x := by
  rw [Algebra.smul_def]
  change collisionPairEvaluation _ _ ((c ⊗ₜ[ℝ] (1 : ℂ)) * x) = _
  rw [map_mul, collisionPairEvaluation_tmul, map_one, mul_one]

theorem eval_a (i j : Bool) :
    collisionPairEvaluation (sheet i) (sheet j) a =
      if i = j then 0 else if i then -Complex.I else Complex.I := by
  rw [a, eval_left_smul, eval_r]
  cases i <;> cases j <;> simp [sheet, Complex.conjAe_coe]

/-- The four evaluations are faithful by the Galois evaluation isomorphism. -/
theorem tensor_ext {x y : Tensor}
    (h : ∀ i j : Bool, collisionPairEvaluation (sheet i) (sheet j) x =
      collisionPairEvaluation (sheet i) (sheet j) y) : x = y := by
  let : Algebra.IsQuadraticExtension ℝ ℂ := { finrank_eq_two' := Complex.finrank_real_complex }
  apply (galoisPairEvaluationEquiv ℝ ℂ ℂ (sheet false)).injective
  apply Subtype.ext
  funext p
  obtain ⟨i, hi⟩ := sheet_surjective p.1
  obtain ⟨j, hj⟩ := sheet_surjective p.2
  change collisionPairEvaluation p.1 p.2 x = collisionPairEvaluation p.1 p.2 y
  rw [← hi, ← hj, h]

end HodgeConjecture.GaloisResidual

end
