module

public import HodgeConjecture.LinearAlgebra.InvolutionSplitting
public import HodgeConjecture.Realization.Betti.ProjectiveLineProductSwap
import Mathlib.Tactic.Module

/-!
# Reflection on the two rulings

On the smooth product the action comes from the factor-exchange scheme
isomorphism. The coefficient in its reflection formula is restriction to
the graph of conjugation. Its reflecting vector is independently realized
from the ordinary rational Chow quotient and from relative Thom classes.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace HodgeConjecture.QuadricReflection

open CategoryTheory ProjectiveLineProductBetti ProjectiveLineProductGraph
open ProjectiveLineProductSpanning ProjectiveLineProductChowFiberRealization
open ProjectiveLineProductRulingSupport
open ProjectiveLineConjugation (pointMap)
open InvolutionSplitting

/-- H − V in H². Its graph evaluation is −2. -/
def delta : ProductH2 := ordinaryChowCycleClass signedRulings

theorem delta_eq : delta = secondClass - firstClass := realize_signedRulings

theorem delta_pairing : test pointMap delta = -2 := signed_test

theorem delta_ne_zero : delta ≠ 0 := by
  intro e
  have h := delta_pairing
  rw [e, map_zero] at h
  exact neg_ne_zero.mpr (by decide : (2 : ℚ) ≠ 0) h.symm

/-- The ruling evaluation pairing uses the two original restrictions. -/
theorem signed_pairing (z : ProductH2) :
    rulingTest signedRulings z = test pointMap z :=
  (test_conj_iff signedRulings).mpr rfl z

/-- The pullback exchanges the factors. Its rank-one difference from
the identity has the sign of the surface Picard–Lefschetz formula. -/
theorem reflection (z : ProductH2) : swap z = z + test pointMap z • delta := by
  obtain ⟨a,b,rfl⟩ := classes_span z
  rw [map_add, map_smul, map_smul, swap_first, swap_second,
    map_add, map_smul, map_smul, test_first, test_second, degree_conj, delta_eq]
  simp only [smul_eq_mul]
  module

/-- Recover the full anti-invariant projector by the original probe,
including on inputs with an invariant part. -/
theorem sign_formula (z : ProductH2) :
    sign swap z = (-test pointMap z / 2) • delta := by
  rw [InvolutionSplitting.sign_apply, reflection]
  module

theorem sign_supported (z : ProductH2) (γ : SingularSupports.Supported ProductSpace F 2) :
    SingularSupports.forget ProductSpace F 2 γ = sign swap z ↔
      γ = (-test pointMap z / 2) • (secondLift - firstLift) := by
  rw [← forget_bijective.1.eq_iff (a := γ)
    (b := (-test pointMap z / 2) • (secondLift - firstLift))]
  rw [map_smul, map_sub, forget_firstLift, forget_secondLift, sign_formula, delta_eq]

theorem sign_forget (γ : SingularSupports.Supported ProductSpace F 2) :
    SingularSupports.forget ProductSpace F 2 (sign swapSupported γ) =
      sign swap (SingularSupports.forget ProductSpace F 2 γ) :=
  sign_natural _ forget_swapSupported γ

theorem swap_delta : swap delta = -delta := by
  rw [delta_eq, map_sub, swap_second, swap_first, neg_sub]

theorem sign_delta : sign swap delta = delta := by
  rw [InvolutionSplitting.sign_apply, swap_delta]
  module

theorem average_zero_iff (z : ProductH2) :
    average swap z = 0 ↔ test (𝟙 Line) z = 0 := by
  rw [← sign_fixed_iff, sign_formula, diagonal_kernel_iff, map_smul, delta, eq_comm]

theorem sign_zero_iff (z : ProductH2) : sign swap z = 0 ↔ test pointMap z = 0 := by
  rw [sign_formula, smul_eq_zero]
  simp [delta_ne_zero]

theorem sign_range_delta :
    LinearMap.range (sign swap) = Submodule.span ℚ {delta} := by
  ext z
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_, (sign_formula _).symm⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a • delta, by rw [map_smul, sign_delta]⟩

theorem diagonal_kernel :
    LinearMap.ker (test (𝟙 Line)) = LinearMap.range (1 - swap : Module.End ℚ ProductH2) ∧
    LinearMap.ker (test (𝟙 Line)) = LinearMap.range (sign swap) ∧
    LinearMap.ker (test (𝟙 Line)) = Submodule.span ℚ {delta} := by
  have h : LinearMap.ker (test (𝟙 Line)) = LinearMap.range (sign swap) := by
    rw [sign_range swap_involutive]
    ext z
    exact (average_zero_iff z).symm
  exact ⟨h.trans (sign_range_sub swap), h, h.trans sign_range_delta⟩

/-- Any linear realization killing the difference factors through the
sum of the two weights. This also tests equality on the actual basis. -/
theorem factors_iff {W : Type*} [AddCommGroup W] [Module ℚ W]
    (L : ProductH2 →ₗ[ℚ] W) :
    L delta = 0 ↔ ∀ z, L z = test (𝟙 Line) z • L firstClass := by
  rw [delta_eq, map_sub, sub_eq_zero]
  constructor
  · intro h z
    obtain ⟨a,b,rfl⟩ := classes_span z
    rw [map_add, map_smul, map_smul, h, map_add, map_smul, map_smul,
      test_first, test_second, degree_id, smul_eq_mul, smul_eq_mul, mul_one, mul_one, add_smul]
  · intro h
    simpa using h secondClass

/-- The common specialized class must remain nonzero. This is necessary
as well as sufficient for the kernel to be exactly the signed line. -/
theorem kernel_criterion {W : Type*} [AddCommGroup W] [Module ℚ W]
    (L : ProductH2 →ₗ[ℚ] W) :
    LinearMap.ker L = Submodule.span ℚ {delta} ↔
      L firstClass = L secondClass ∧ L firstClass ≠ 0 := by
  rw [← diagonal_kernel.2.2]
  constructor
  · intro h
    have e (z) : L z = 0 ↔ test (𝟙 Line) z = 0 := by
      rw [← LinearMap.mem_ker, ← LinearMap.mem_ker, h]
    refine ⟨?_, fun hz ↦ ?_⟩
    · rw [← sub_eq_zero, ← map_sub, e]
      simp
    · simpa using (e firstClass).mp hz
  · rintro ⟨h,hn⟩
    have hδ : L delta = 0 := by rw [delta_eq, map_sub, h, sub_self]
    ext z
    rw [LinearMap.mem_ker, LinearMap.mem_ker, (factors_iff L).mp hδ z, smul_eq_zero]
    simp only [hn, or_false]

/-- On ordinary Chow, exchange the two geometric fiber generators
using the proved presentation of the quotient. -/
def swapChow : Module.End ℚ Chow :=
  let e := fiberChowEquiv fiberChowSection_injective
  e.toLinearMap.comp ((LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap.comp e.symm.toLinearMap)

theorem swapChow_section (a b : ℚ) :
    swapChow (fiberChowSection (a,b)) = fiberChowSection (b,a) := by
  let e := fiberChowEquiv fiberChowSection_injective
  change e (Prod.swap (e.symm (e (a,b)))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem chow_square (c : Chow) :
    ordinaryChowCycleClass (swapChow c) = swap (ordinaryChowCycleClass c) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := fiberChowSection_surjective c
  rw [swapChow_section]
  simp only [fiberChowSection, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
    ordinaryChowCycleClass_first, ordinaryChowCycleClass_second, swap_first, swap_second]
  rw [add_comm]

theorem swapChow_involutive : Function.Involutive swapChow := by
  intro c
  apply ordinaryChowCycleClass_injective
  rw [chow_square, chow_square, swap_involutive]

theorem chow_sign (c : Chow) :
    sign swapChow c = (-test pointMap (ordinaryChowCycleClass c) / 2) • signedRulings := by
  apply ordinaryChowCycleClass_injective
  rw [sign_natural ordinaryChowCycleClass chow_square, sign_formula, map_smul, delta]

/-- The comparison has both mixed components zero for the sign projectors. -/
theorem mixed_zero :
    (∀ c, (1 - sign swap : Module.End ℚ ProductH2)
      (ordinaryChowCycleClass (sign swapChow c)) = 0) ∧
    (∀ c, sign swap (ordinaryChowCycleClass ((1 - sign swapChow : Module.End ℚ Chow) c)) = 0) :=
  (comparison_iff (projections swapChow_involutive).2.1 (projections swap_involutive).2.1
    ordinaryChowCycleClass).mp (sign_natural _ chow_square)

end HodgeConjecture.QuadricReflection

end
