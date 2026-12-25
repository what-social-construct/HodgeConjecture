module

public import HodgeConjecture.Realization.Betti.QuadricCoverage
public import HodgeConjecture.Realization.Chow.RestrictedResidual
import Mathlib.Tactic.NormNum

/-!
# Correcting the two ordered edges on the quadric

Here the reading is diagonal restriction. Its kernel is the specialization
kernel, which provides a cancellation example independent of the Hodge
filtration. The symmetric lift recovers the geometric sign projector.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricRestricted

open CategoryTheory ProjectiveLineProductBetti ProjectiveLineProductGraph
open ProjectiveLineProductChowFiberRealization
open QuadricRulingRepresentatives (betti chow_square)
open QuadricRulingTransport (chow_edges betti_off betti_cubic)
open QuadricReflection (delta delta_ne_zero)
open QuadricCollision (off)
open QuadricResidualPairs (residual_off)
open SplitResidualProbes (residual edge cubic)
open RestrictedVariations SplitResidualObstruction InvolutionSplitting

/-- Lift a diagonal reading equally onto the two rulings. -/
def liftReading : ℚ →ₗ[ℚ] ProductH2 :=
  (LinearMap.id : Module.End ℚ ℚ).smulRight ((2 : ℚ)⁻¹ • (firstClass + secondClass))

theorem liftReading_apply (a : ℚ) :
    liftReading a = (a / 2) • (firstClass + secondClass) := by
  change a • ((2 : ℚ)⁻¹ • (firstClass + secondClass)) = _
  rw [smul_smul, div_eq_mul_inv]

theorem sectionOn :
    SectionOn (test (𝟙 Line)) liftReading ((residual ℂ Bool).map betti) := by
  intro z _
  rw [liftReading_apply]
  constructor
  · apply Submodule.smul_mem
    refine ⟨off, ?_, betti_off⟩
    rw [← QuadricSheetExchange.range_residual_eq]
    exact ⟨off, residual_off⟩
  · rw [map_smul, map_add, test_first, test_second, degree_id, smul_eq_mul, one_add_one_eq_two,
      div_mul_cancel₀ _ (by norm_num)]

/-- The chart remainder identifies the correction without a choice of
coordinates on all of H². -/
theorem correct_eq_sign : correct (test (𝟙 Line)) liftReading = sign swap := by
  apply LinearMap.ext
  intro z
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (QuadricCoverage.remainder z)
  have h := congrArg (test (𝟙 Line)) ha
  rw [map_smul, map_add, test_first, test_second, degree_id, smul_eq_mul, one_add_one_eq_two,
    map_sub, QuadricResidualProbe.diagonal_sign, sub_zero] at h
  rw [correct_apply, liftReading_apply, ← h, mul_div_cancel_right₀ _ (by norm_num), ha,
    sub_sub_cancel]

/-- Both readings are one. The difference of the two edges is nevertheless
a nonzero class in the kernel. -/
theorem cancellation :
    test (𝟙 Line) (betti (edge ℂ false true)) = 1 ∧
    test (𝟙 Line) (betti (edge ℂ true false)) = 1 ∧
    betti (cubic ℂ false true) ≠ 0 ∧ test (𝟙 Line) (betti (cubic ℂ false true)) = 0 := by
  have h₁ : test (𝟙 Line) (betti (edge ℂ false true)) = 1 := by
    rw [← chow_square, chow_edges.1, ordinaryChowCycleClass_first, test_first]
  have h₂ : test (𝟙 Line) (betti (edge ℂ true false)) = 1 := by
    rw [← chow_square, chow_edges.2, ordinaryChowCycleClass_second, test_second, degree_id]
  refine ⟨h₁, h₂, betti_cubic.symm ▸ delta_ne_zero, ?_⟩
  rw [SplitResidualProbes.cubic_eq ℂ (by decide : false ≠ true), map_sub, map_sub, h₁, h₂,
    sub_self]

theorem restricted_image :
    (residual ℂ Bool).map betti ⊓ LinearMap.ker (test (𝟙 Line)) =
      LinearMap.ker QuadricSpecialization.specialize := by
  rw [← map_correct _ _ sectionOn, correct_eq_sign, ← Submodule.map_comp,
    QuadricResidualTransport.projected_image]

/-- The corrected comparison has Chow lifts from the local graph calculation. -/
theorem corrected_vanishes :
    Vanishes ℂ ordinaryChowCycleClass ((correct (test (𝟙 Line)) liftReading).comp betti) := by
  rw [correct_eq_sign]
  intro i j _
  exact (obstruction_eq_zero_iff ℂ _ _ _).mpr ⟨_, QuadricResidualProbe.chow _⟩

end HodgeConjecture.QuadricRestricted
