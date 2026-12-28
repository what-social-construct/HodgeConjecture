module

public import HodgeConjecture.Realization.Betti.QuadricResidualTransport
public import HodgeConjecture.Realization.Chow.ToricAlternatingLift
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Recovering raw ruling cycles from the alternating Chow projector

Use the conjugation graph, one actual ruling and its scheme pushforward.
The recovery works for any selector on the two labels. Agreement with
the old representatives is checked in the cycle module.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricAlternatingLift

open SchemeCycles ProjectiveLineProductBetti ProjectiveLineProductGraph
open ProjectiveLineProductChow ProjectiveLineProductChowFiberRealization
open ProjectiveLineConjugation (pointMap)
open QuadricCollision (Pairs)
open QuadricRulingPush QuadricRulingRepresentatives QuadricRulingTransport
open SplitChowCorrespondence SplitResidualProbes ExchangeReadings

def realize : RulingCycles →ₗ[ℚ] ProductH2 :=
  ordinaryChowCycleClass.comp (rationalClassMap (dimensionFunction ℂ) 1)

def vertical : RulingCycles := cycleSection (1,0)

theorem vertical_reading : test pointMap (realize vertical) = 1 := by
  rw [realize, LinearMap.comp_apply, vertical, class_cycleSection, fiberChowSection_first,
    ordinaryChowCycleClass_first, test_first]

theorem vertical_exchange : realize (cyclePush vertical) = swap (realize vertical) := by
  rw [realize, LinearMap.comp_apply, class_cyclePush, realize_push, LinearMap.comp_apply]

/-- Detection uses the local chart computation of the sign component. -/
theorem detect (z : ProductH2) (hz : test pointMap z = 0) : swap z = z := by
  have h := QuadricResidualProbe.sign_from_chart z
  rw [hz, neg_zero, zero_div, zero_smul, InvolutionSplitting.sign_apply] at h
  exact (sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (by norm_num))).symm

def representative : ProductH2 →ₗ[ℚ] RulingCycles :=
  onePair realize (test pointMap) vertical (cyclePush vertical)

theorem realize_representative (z : ProductH2) :
    realize (representative z) = InvolutionSplitting.sign swap z :=
  realize_onePair realize swap ⊤ (test pointMap) (fun y _ ↦ detect y) (by trivial)
    vertical_exchange (vertical_reading.trans_ne one_ne_zero) (by trivial)

theorem representative_push (z : ProductH2) :
    cyclePush (representative z) = -representative z := by
  have h : cyclePush (cyclePush vertical) = vertical := by
    rw [vertical, push_cycleSection, push_cycleSection]
  rw [representative, onePair_apply, map_smul, map_smul, map_sub, h, ← neg_sub,
    smul_neg, smul_neg]

theorem representative_cubic :
    representative (betti (cubic ℂ false true)) = cyclePush vertical - vertical := by
  rw [representative, onePair_apply, vertical_reading, cubic_graph_test]
  module

theorem cubic_class :
    rationalClassMap (dimensionFunction ℂ) 1 (representative (betti (cubic ℂ false true))) =
      signedRulings := by
  rw [representative_cubic, map_sub, class_cyclePush, vertical, class_cycleSection,
    fiberChowSection_first, push_first, signedRulings]

variable (U : Submodule ℚ Pairs)

local notation "A" => alternatingCorrespondence ℂ U

theorem realize_alternating (x : Pairs) :
    realize (representative (betti (action ℂ A x))) = betti (action ℂ A x) := by
  refine onePair_alternating ℂ U realize betti swap ⊤ (fun _ _ _ _ ↦ by trivial)
    ?_ (test pointMap) (fun z _ ↦ detect z) (by trivial) vertical_exchange
    (vertical_reading.trans_ne one_ne_zero) x
  intro i j hij hc
  exact negative_of_reversal ℂ U betti swap (fun y _ ↦ betti_reverse y) hij hc

/-- The half-difference construction and the source projection agree
before passage to rational equivalence, for every input correspondence. -/
theorem representative_alternating (x : Pairs) :
    representative (betti (action ℂ A x)) = cycle (action ℂ A x) := by
  have hm (z : ProductH2) : representative z ∈ LinearMap.range cycleSection := by
    rw [representative, onePair_apply]
    apply Submodule.smul_mem
    apply Submodule.smul_mem
    rw [vertical, push_cycleSection]
    exact (LinearMap.range cycleSection).sub_mem ⟨_, rfl⟩ ⟨_, rfl⟩
  exact (cycle_unique _ (hm _)).mp (realize_alternating U x)

end HodgeConjecture.QuadricAlternatingLift
