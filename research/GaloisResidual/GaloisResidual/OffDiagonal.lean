module

public import GaloisResidual.Intrinsic
public import GaloisObstructionTheory.Hodge.Collision.SupportedDiagonalFunctions

/-!
# Functions supported away from the diagonal

For every finite separable field extension the residual is the kernel of
diagonal multiplication. Off-diagonal evaluations alone distinguish its
elements. The residual quotient can be zero. No choice of sheets is used
to construct the equivalence.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace HodgeConjecture.GaloisResidual

open CollisionIdeals
open scoped CollisionIdeals

universe u v
variable (K L : Type u) [Field K] [Field L] [Algebra K L]

local notation "C" => CollisionAlgebra K L
local notation "D" => C ⧸ collisionOffDiagonalIdeal K L
local notation "q" => Ideal.Quotient.mkₐ L (collisionOffDiagonalIdeal K L)

def offSupport : Submodule L C :=
  LinearMap.ker (Algebra.TensorProduct.lmul'' K : C →ₐ[L] L).toLinearMap

variable [FiniteDimensional K L] [Algebra.IsSeparable K L]
local notation "Φ" => finiteSeparableCollisionProductEquiv K L

theorem mem_offSupport (x : C) :
    x ∈ offSupport K L ↔ residualUnit K L * x = x := by
  change (Φ x).1 = 0 ↔ _
  rw [← (Φ).injective.eq_iff (a := residualUnit K L * x) (b := x), residual_action]
  exact ⟨fun h ↦ Prod.ext h.symm rfl, fun h ↦ (congrArg Prod.fst h).symm⟩

theorem offSupport_range :
    offSupport K L = LinearMap.range (LinearMap.mulLeft L (residualUnit K L)) := by
  ext x
  rw [mem_offSupport]
  constructor
  · intro h
    exact ⟨x,h⟩
  · rintro ⟨y,rfl⟩
    change residualUnit K L * (residualUnit K L * y) = residualUnit K L * y
    rw [← mul_assoc, show residualUnit K L * residualUnit K L = _ from residual_idempotent K L]

/-- Restriction to the residual, with inverse extension by zero. -/
def offEquiv : offSupport K L ≃ₗ[L] D where
  toLinearMap := (q).toLinearMap.comp (offSupport K L).subtype
  invFun y := ⟨(Φ).symm (0,y), by
    change (Φ ((Φ).symm (0,y))).1 = 0
    rw [(Φ).apply_symm_apply]⟩
  left_inv x := by
    apply Subtype.ext
    apply (Φ).injective
    rw [(Φ).apply_symm_apply]
    exact Prod.ext (Eq.symm x.property) rfl
  right_inv y := congrArg Prod.snd ((Φ).apply_symm_apply (0,y))

theorem extend_restrict (x : C) :
    ((offEquiv K L).symm (q x)).val = residualUnit K L * x := by
  apply (Φ).injective
  change Φ ((Φ).symm (0,q x)) = _
  rw [(Φ).apply_symm_apply, residual_action]

/-- All tests may be performed over a single finite Galois splitting field. -/
theorem quotient_eq_iff {N : Type v} [Field N] [Algebra K N] [FiniteDimensional K N]
    [IsGalois K N] (ι : L →ₐ[K] N) (x y : C) :
    q x = q y ↔ ∀ i j : L →ₐ[K] N, i ≠ j →
      collisionPairEvaluation i j x = collisionPairEvaluation i j y := by
  classical
  have H : q x = q y ↔ residualUnit K L * x = residualUnit K L * y := by
    rw [← (Φ).injective.eq_iff (a := residualUnit K L * x) (b := residualUnit K L * y),
      residual_action, residual_action, Prod.mk.injEq, and_iff_right rfl]
  rw [H]
  constructor
  · intro h i j hne
    have e := congrArg (collisionPairEvaluation i j) h
    simpa only [map_mul, eval_residual, ite_eq_right hne, one_mul] using e
  · intro h
    apply (galoisPairEvaluationEquiv K L N ι).injective
    apply Subtype.ext
    funext p
    change collisionPairEvaluation p.1 p.2 (_ * x) = collisionPairEvaluation p.1 p.2 (_ * y)
    rw [map_mul, map_mul, eval_residual]
    by_cases he : p.1 = p.2
    · simp only [ite_eq_left he, zero_mul]
    · rw [h _ _ he]

theorem off_ext_iff {N : Type v} [Field N] [Algebra K N] [FiniteDimensional K N]
    [IsGalois K N] (ι : L →ₐ[K] N) (x y : offSupport K L) :
    x = y ↔ ∀ i j : L →ₐ[K] N, i ≠ j →
      collisionPairEvaluation i j x.val = collisionPairEvaluation i j y.val := by
  rw [← (offEquiv K L).injective.eq_iff, ← quotient_eq_iff K L ι]
  rfl

/-- Without a chosen splitting field, use the canonical normal closure internally. -/
theorem off_ext {x y : offSupport K L}
    (h : ∀ (N : Type u) [Field N] [Algebra K N] (i j : L →ₐ[K] N), i ≠ j →
      collisionPairEvaluation i j x.val = collisionPairEvaluation i j y.val) : x = y := by
  let N := CanonicalNormalClosure K L
  let B := canonicalNormalClosureData K L
  let : FiniteDimensional K N := B.finiteNormal
  let : IsGalois K N := canonicalNormalClosure_isGalois K L
  exact (off_ext_iff K L B.embedding x y).mpr (h N)

/-- No unequal sheets means the residual is empty. -/
theorem off_subsingleton {N : Type v} [Field N] [Algebra K N] [FiniteDimensional K N]
    [IsGalois K N] (ι : L →ₐ[K] N) :
    Subsingleton (offSupport K L) ↔ Subsingleton (L →ₐ[K] N) := by
  classical
  constructor
  · intro h
    let u : offSupport K L := ⟨residualUnit K L, (mem_offSupport K L _).mpr
      (residual_idempotent K L)⟩
    refine ⟨fun i j ↦ by
      by_contra hn
      have e := (off_ext_iff K L ι u 0).mp (h.elim _ _) i j hn
      change collisionPairEvaluation i j (residualUnit K L) = collisionPairEvaluation i j 0 at e
      rw [eval_residual, ite_eq_right hn, map_zero] at e
      exact one_ne_zero e⟩
  · intro h
    exact ⟨fun x y ↦ (off_ext_iff K L ι x y).mpr fun i j hn ↦ (hn (h.elim i j)).elim⟩

end HodgeConjecture.GaloisResidual

end
