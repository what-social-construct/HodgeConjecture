module

public import GaloisResidual.Quadratic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Generation in degrees two and three

Over the base field, products of two differences recover the fixed part
of the residual. Products of three recover the part negated by reversal.
This proof takes place before any choice of a splitting field or basis.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace HodgeConjecture.GaloisResidual

open scoped TensorProduct

universe u
variable (K L : Type u) [Field K] [Field L] [Algebra K L]
local notation "C" => CollisionAlgebra K L
local notation "τ" => Algebra.TensorProduct.comm K L L

def cubic : Submodule K C :=
  Submodule.span K {w | ∃ x y z : L, w = diff K x * (diff K y * diff K z)}

theorem diff_mul_quadratic (x : L) {w : C} (hw : w ∈ quadratic K L) :
    diff K x * w ∈ cubic K L := by
  let f := LinearMap.mulLeft K (diff K x)
  suffices quadratic K L ≤ (cubic K L).comap f from this hw
  apply Submodule.span_le.mpr
  rintro _ ⟨y, z, rfl⟩
  exact Submodule.subset_span ⟨x,y,z,rfl⟩

theorem cubic_of_mem {w : C} (hw : w ∈ cubic K L) :
    w ∈ offSupport K L ∧ τ w = -w := by
  unfold cubic at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x,y,z,rfl⟩ := hw
    constructor
    · have h := (quadratic_of_mem K L (diff_mul_diff_mem K L y z)).1
      let μ := (Algebra.TensorProduct.lmul'' K : C →ₐ[L] L)
      change μ (diff K y * diff K z) = 0 at h
      change μ (_ * _) = 0
      rw [map_mul, h, mul_zero]
    · rw [map_mul, map_mul, comm_diff, comm_diff, comm_diff, neg_mul_neg, neg_mul]
  | zero => exact ⟨Submodule.zero_mem _, by rw [map_zero, neg_zero]⟩
  | add x y _ _ hx hy =>
    exact ⟨Submodule.add_mem _ hx.1 hy.1, by rw [map_add, hx.2, hy.2, neg_add]⟩
  | smul c x _ hx =>
    exact ⟨((offSupport K L).restrictScalars K).smul_mem c hx.1,
      by rw [map_smul, hx.2, smul_neg]⟩

variable [FiniteDimensional K L] [Algebra.IsSeparable K L] [NeZero (2 : K)]

local notation "ρ" => residualUnit K L

private theorem symmetric_factor (y : L) :
    ρ * (y ⊗ₜ[K] (1 : L) + (1 : L) ⊗ₜ[K] y) ∈ quadratic K L := by
  apply (quadratic_iff K L _).mpr
  constructor
  · rw [mem_offSupport, ← mul_assoc,
      show ρ * ρ = ρ from residual_idempotent K L]
  · rw [map_mul, residual_flip, map_add]
    simp only [Algebra.TensorProduct.comm_tmul, add_comm]

private theorem wedge (x y : L) :
    ρ * (x ⊗ₜ[K] y - y ⊗ₜ[K] x) ∈ cubic K L := by
  have h := (cubic K L).sub_mem
    (diff_mul_quadratic K L x (symmetric_factor K L y))
    (diff_mul_quadratic K L y (symmetric_factor K L x))
  apply ((cubic K L).smul_mem_iff (NeZero.ne (2 : K))).mp
  convert h using 1
  rw [two_smul, mul_left_comm (diff K x) ρ, mul_left_comm (diff K y) ρ]
  simp only [diff, sub_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [mul_comm y x]
  ring

theorem antisymmetrize_mem (w : C) : ρ * (w - τ w) ∈ cubic K L := by
  induction w using TensorProduct.inductionOn with
  | tmul x y => simpa only [Algebra.TensorProduct.comm_tmul] using wedge K L x y
  | add x y hx hy =>
    rw [map_add, add_sub_add_comm, mul_add]
    exact (cubic K L).add_mem hx hy

theorem cubic_iff (w : C) :
    w ∈ cubic K L ↔ w ∈ offSupport K L ∧ τ w = -w := by
  refine ⟨cubic_of_mem K L, ?_⟩
  rintro ⟨hw,ht⟩
  have h := antisymmetrize_mem K L w
  rw [ht, sub_neg_eq_add, mul_add, (mem_offSupport K L _).mp hw, ← two_smul K] at h
  exact ((cubic K L).smul_mem_iff (NeZero.ne (2 : K))).mp h

theorem residual_generation :
    (offSupport K L).restrictScalars K = quadratic K L ⊔ cubic K L := by
  apply le_antisymm
  · intro w hw
    change w ∈ offSupport K L at hw
    have hf : τ (τ w) = w := by
      change (τ).symm (τ w) = w
      exact (τ).symm_apply_apply w
    have hs : τ w ∈ offSupport K L := by
      rw [mem_offSupport] at hw ⊢
      simpa only [map_mul, residual_flip] using congrArg (τ) hw
    have hq := (quadratic_iff K L (w + τ w)).mpr
      ⟨(offSupport K L).add_mem hw hs, by rw [map_add, hf, add_comm]⟩
    have hc := (cubic_iff K L (w - τ w)).mpr
      ⟨(offSupport K L).sub_mem hw hs, by rw [map_sub, hf, neg_sub]⟩
    apply (Submodule.smul_mem_iff _ (NeZero.ne (2 : K))).mp
    exact Submodule.mem_sup.mpr ⟨_, hq, _, hc, by rw [two_smul]; abel⟩
  · exact sup_le (fun w hw ↦ ((quadratic_iff K L w).mp hw).1)
      (fun w hw ↦ ((cubic_iff K L w).mp hw).1)

theorem residual_disjoint : Disjoint (quadratic K L) (cubic K L) := by
  rw [Submodule.disjoint_def]
  intro w hw hv
  have h := ((quadratic_iff K L w).mp hw).2.symm.trans ((cubic_iff K L w).mp hv).2
  have hz : (2 : K) • w = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp hz).resolve_left (NeZero.ne _)

end HodgeConjecture.GaloisResidual

end
