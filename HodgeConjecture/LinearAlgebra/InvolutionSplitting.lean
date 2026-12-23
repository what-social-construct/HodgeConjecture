module

public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Idempotents
import Mathlib.Tactic.Module

/-!
# Rational projections of an involution

The splitting on a space with an involution differs from selecting the
diagonal subset of a space of ordered pairs. A comparison with another
idempotent requires both mixed components to vanish.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace HodgeConjecture.InvolutionSplitting

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

def average (s : Module.End ℚ V) : Module.End ℚ V := (1 / 2 : ℚ) • (1 + s)
def sign (s : Module.End ℚ V) : Module.End ℚ V := (1 / 2 : ℚ) • (1 - s)

theorem average_apply (s : Module.End ℚ V) (x : V) :
    average s x = (1 / 2 : ℚ) • (x + s x) := rfl

theorem sign_apply (s : Module.End ℚ V) (x : V) :
    sign s x = (1 / 2 : ℚ) • (x - s x) := rfl

theorem sum (s : Module.End ℚ V) : average s + sign s = 1 := by
  ext x
  change (1 / 2 : ℚ) • (x + s x) + (1 / 2 : ℚ) • (x - s x) = x
  module

theorem projections {s : Module.End ℚ V} (hs : Function.Involutive s) :
    IsIdempotentElem (average s) ∧ IsIdempotentElem (sign s) ∧
    average s * sign s = 0 ∧ sign s * average s = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> change _ * _ = _ <;> apply LinearMap.ext <;> intro x <;>
    simp only [Module.End.mul_apply, sign_apply, average_apply,
      map_smul, map_sub, map_add, hs x, LinearMap.zero_apply] <;> module

theorem sign_fixed_iff (s : Module.End ℚ V) (x : V) :
    sign s x = x ↔ average s x = 0 := by
  have h := LinearMap.congr_fun (sum s) x
  change average s x + sign s x = x at h
  exact ⟨fun e ↦ add_right_cancel (h.trans (by rw [e, zero_add])),
    fun e ↦ by rwa [e, zero_add] at h⟩

theorem sign_range {s : Module.End ℚ V} (hs : Function.Involutive s) :
    LinearMap.range (sign s) = LinearMap.ker (average s) := by
  ext x
  change (∃ y, sign s y = x) ↔ average s x = 0
  rw [← sign_fixed_iff]
  exact ⟨by rintro ⟨y,rfl⟩; exact LinearMap.congr_fun (projections hs).2.1 y, fun e ↦ ⟨x,e⟩⟩

theorem sign_range_sub (s : Module.End ℚ V) :
    LinearMap.range (sign s) = LinearMap.range (1 - s) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(1 / 2 : ℚ) • y, by rw [map_smul]; rfl⟩
  · rintro ⟨y, rfl⟩
    refine ⟨(2 : ℚ) • y, ?_⟩
    rw [map_smul, sign_apply]
    change (2 : ℚ) • (1 / 2 : ℚ) • (y - s y) = y - s y
    module

theorem sign_natural {s : Module.End ℚ V} {t : Module.End ℚ W} (L : V →ₗ[ℚ] W)
    (h : ∀ x, L (s x) = t (L x)) (x : V) :
    L (sign s x) = sign t (L x) := by rw [sign_apply, map_smul, map_sub, h, sign_apply]

/-- The two mixed components characterize preservation of any two
specified splittings, with no injectivity or surjectivity hypothesis. -/
theorem comparison_iff {P : Module.End ℚ V} {Q : Module.End ℚ W}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (L : V →ₗ[ℚ] W) :
    (∀ x, L (P x) = Q (L x)) ↔
      (∀ x, (1 - Q : Module.End ℚ W) (L (P x)) = 0) ∧
      (∀ x, Q (L ((1 - P : Module.End ℚ V) x)) = 0) := by
  simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, sub_eq_zero]
  constructor
  · intro h
    exact ⟨fun x ↦ by rw [h x]; exact (LinearMap.congr_fun hQ (L x)).symm,
      fun x ↦ by rw [← h (P x), ← h x]; exact congrArg L (LinearMap.congr_fun hP x).symm⟩
  · rintro ⟨a,b⟩ x
    exact (a x).trans (b x).symm

end HodgeConjecture.InvolutionSplitting

end
