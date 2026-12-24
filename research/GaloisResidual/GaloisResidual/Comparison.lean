module

public import GaloisResidual.Graph
public import GaloisResidual.Exclusion
public import GaloisResidual.Cubic
public import HodgeConjecture.Realization.Chow.Examples.SplitResidualProbes
public import HodgeConjecture.Realization.Betti.QuadricVanishingCycle
import Mathlib.Tactic.Ring

/-!
# Comparison of the two difference probes

A single normalized geometric probe selects an ordered difference in
split Chow. Over the real field the same direction is the difference
of the two tensor placements of the imaginary unit, divided by two.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace HodgeConjecture.GaloisResidual

open CategoryTheory SplitChowCorrespondence ProjectiveLineProductBetti
open ProjectiveLineProductGraph QuadricCollision QuadricComparison
open QuadricResidualPairs (alt)
open QuadricSpecialization QuadricRulingHomology
open ProjectiveLineConjugation (pointMap)
open ProjectiveLineProductChowFiberRealization InvolutionSplitting

/-- Single-probe exclusion on the projected part by the chart calculation. -/
theorem graph_exclusion :
    ResidualExclusion.blind (sign swap) (test pointMap) = ⊥ := by
  rw [ResidualExclusion.separates_iff]
  intro z w h
  rw [QuadricResidualProbe.conjugation_sign, QuadricResidualProbe.conjugation_sign] at h
  exact (QuadricResidualProbe.probe_iff z w).mp h

/-- Apply the exclusion criterion to the Chow image. -/
theorem sign_algebraic :
    LinearMap.range (sign swap) ≤ LinearMap.range ordinaryChowCycleClass := by
  rw [ResidualExclusion.realization_iff _ (test pointMap), graph_exclusion]
  refine ⟨?_, bot_le⟩
  rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
  let c := (-test pointMap z / 2) • signedRulings
  refine ⟨ordinaryChowCycleClass c, ⟨?_, ⟨c,rfl⟩⟩, ?_⟩
  · refine ⟨_, (sign_fixed_iff _ _).mpr ?_⟩
    dsimp only [c]
    rw [map_smul, realize_signedRulings, average_apply, map_smul, map_sub swap,
      swap_first, swap_second, ← neg_sub secondClass, smul_neg, add_neg_cancel, smul_zero]
  · rw [QuadricResidualProbe.conjugation_sign]
    dsimp only [c]
    rw [map_smul, map_smul, signed_test, smul_eq_mul]
    ring

theorem split_residual :
    SplitResidualProbes.residual ℂ Bool = LinearMap.range QuadricResidualPairs.residual := by
  ext x
  rw [SplitResidualProbes.mem_residual_iff, QuadricResidualPairs.mem_range_residual_iff]

theorem probe_false : SplitResidualProbes.probe ℂ false = alt := by
  apply (matrixAlgEquiv ℂ Bool).injective
  ext j i
  rw [SplitResidualProbes.probe_entries, QuadricResidualPairs.alt_entries]
  cases i <;> cases j <;> simp

theorem diff_I : diff ℝ Complex.I = a + a := by
  apply tensor_ext
  intro i j
  rw [eval_diff, map_add, eval_a]
  cases i <;> cases j <;> simp [sheet, Complex.conjAe_coe, sub_eq_add_neg]

theorem normalized (z : ProductH2) (hz : test pointMap z = 1) :
    QuadricResidualPairs.residual (tests z) = SplitResidualProbes.probe ℂ false ∧
    r * graphValue z = a ∧ (r * graphValue z) ^ 2 = -r := by
  rw [QuadricResidualPairs.residual_tests, hz, one_smul, probe_false,
    graph_alternating, hz, Rat.cast_one, one_smul, pow_two, a_sq]
  exact ⟨rfl,rfl,rfl⟩

/-- The lost class is the direction of a pair of equal outputs of specialization. -/
def equalRulings : ProjectorReadout.equalPairs sp :=
  ⟨(vertical,horizontal),sp_horizontal.symm⟩

theorem direction :
    ((ProjectorReadout.equalPairsEquiv sp equalRulings).2).val = vanishingCycle :=
  vanishingCycle_eq.symm

theorem vanishing_iff (z : ProductH2) :
    sp (rulings z) = 0 ↔ r * graphValue z = graphValue z := by
  rw [specialize_zero_iff]
  constructor
  · intro h
    rw [graph_alternating, graphValue, h, Rat.cast_zero, zero_smul, zero_add]
  · intro h
    have e := congrArg (CollisionIdeals.collisionPairEvaluation (sheet false) (sheet false)) h
    rw [map_mul, eval_r, graphValue, map_add, map_smul, map_smul, eval_e, eval_a] at e
    simpa using e.symm

/-- On the specialization kernel a residual reading recovers the Chow witness. -/
theorem recover_vanishing (z : ProductH2) (hz : sp (rulings z) = 0)
    (c : ℚ) (hc : (probe (graphValue z)).im = c) :
    ordinaryChowCycleClass ((-c / 2) • signedRulings) = z := by
  rw [residual_chow z c hc, sign_fixed_iff, QuadricReflection.average_zero_iff]
  exact (specialize_zero_iff z).mp hz

end HodgeConjecture.GaloisResidual

end
