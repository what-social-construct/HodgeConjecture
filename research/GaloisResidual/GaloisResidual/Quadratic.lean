module

public import GaloisResidual.OffDiagonal
import Mathlib.Tactic.Abel

/-!
# Symmetric residual tensors are products of differences

Differences of the two embeddings of L in its tensor square vanish on
the diagonal and change sign under exchange. Their pairwise products
span the whole symmetric part of the diagonal kernel when two is
invertible. This characterization needs no separability hypothesis.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace HodgeConjecture.GaloisResidual

open CollisionIdeals
open scoped TensorProduct

universe u v

section Difference

variable (K : Type u) {L : Type u} [Field K] [Field L] [Algebra K L]

def diff (x : L) : CollisionAlgebra K L := x ⊗ₜ[K] 1 - 1 ⊗ₜ[K] x

theorem comm_diff (x : L) : Algebra.TensorProduct.comm K L L (diff K x) = -diff K x := by
  rw [diff, map_sub, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul, neg_sub]

theorem eval_diff {N : Type v} [Field N] [Algebra K N] (i j : L →ₐ[K] N) (x : L) :
    collisionPairEvaluation i j (diff K x) = i x - j x := by
  simp [diff]

theorem diff_offSupport (x : L) : diff K x ∈ offSupport K L := by
  change Algebra.TensorProduct.lmul' K (diff K x) = 0
  simp [diff]

end Difference

variable (K L : Type u) [Field K] [Field L] [Algebra K L]

local notation "C" => CollisionAlgebra K L
local notation "μ" => (Algebra.TensorProduct.lmul' K : C →ₐ[K] L)
local notation "τ" => Algebra.TensorProduct.comm K L L

theorem eval_comm {N : Type v} [Field N] [Algebra K N] (i j : L →ₐ[K] N) (w : C) :
    collisionPairEvaluation i j (τ w) = collisionPairEvaluation j i w := by
  have h : (collisionPairEvaluation i j).comp (τ).toAlgHom = collisionPairEvaluation j i := by
    apply Algebra.TensorProduct.ext'
    intro x y
    simp [mul_comm]
  exact AlgHom.congr_fun h w

def quadratic : Submodule K C :=
  Submodule.span K {w | ∃ x y : L, w = diff K x * diff K y}

theorem diff_mul_diff_mem (x y : L) :
    diff K x * diff K y ∈ quadratic K L :=
  Submodule.subset_span ⟨x, y, rfl⟩

theorem quadratic_of_mem {w : C} (hw : w ∈ quadratic K L) :
    w ∈ offSupport K L ∧ τ w = w := by
  change μ w = 0 ∧ τ w = w
  unfold quadratic at hw
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, y, rfl⟩ := hz
    have hx : μ (diff K x) = 0 := diff_offSupport K x
    rw [map_mul, hx, zero_mul, map_mul, comm_diff, comm_diff, neg_mul_neg]
    exact ⟨rfl,rfl⟩
  | zero => exact ⟨map_zero _, map_zero _⟩
  | add x y _ _ hx hy => simp only [map_add, hx.1, hy.1, hx.2, hy.2, zero_add, and_self]
  | smul c x _ hx => simp only [map_smul, hx.1, hx.2, smul_zero, and_self]

/-- On pure tensors the corrected symmetrization is a product of two
differences. Tensor induction extends the formula to arbitrary inputs. -/
theorem corrected_symmetrization (w : C) :
    (μ w ⊗ₜ[K] 1 + 1 ⊗ₜ[K] μ w) - (w + τ w) ∈ quadratic K L := by
  induction w using TensorProduct.inductionOn with
  | tmul x y =>
    convert diff_mul_diff_mem K L x y using 1
    simp only [Algebra.TensorProduct.lmul'_apply_tmul, Algebra.TensorProduct.comm_tmul,
      diff, mul_sub, sub_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    abel
  | add x y hx hy =>
    rw [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]
    convert (quadratic K L).add_mem hx hy using 1
    abel

theorem quadratic_iff [NeZero (2 : K)] (w : C) :
    w ∈ quadratic K L ↔ w ∈ offSupport K L ∧ τ w = w := by
  refine ⟨quadratic_of_mem K L, ?_⟩
  rintro ⟨hw, he⟩
  have h := corrected_symmetrization K L w
  change μ w = 0 at hw
  rw [hw, TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add, zero_sub,
    he, ← two_smul K] at h
  have h' := (quadratic K L).smul_mem (2 : K)⁻¹ ((quadratic K L).neg_mem h)
  rwa [neg_neg, inv_smul_smul₀ (NeZero.ne (2 : K))] at h'

variable [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- The intrinsic residual unit is invariant under tensor exchange. -/
theorem residual_flip : τ (residualUnit K L) = residualUnit K L := by
  apply SupportedDiagonalFunctions.ext_fieldPairs K L
  intro N _ _ i j
  rw [eval_comm, eval_residual, eval_residual]
  by_cases h : i = j
  · subst j
    rfl
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

theorem residual_quadratic [NeZero (2 : K)] :
    residualUnit K L ∈ quadratic K L :=
  (quadratic_iff K L _).mpr ⟨(mem_offSupport K L _).mpr (residual_idempotent K L),
    residual_flip K L⟩

end HodgeConjecture.GaloisResidual

end
