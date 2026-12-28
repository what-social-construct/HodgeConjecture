module

public import HodgeConjecture.Realization.Betti.QuadricAlgebraicActions
public import HodgeConjecture.Realization.Chow.ToricSampleCycles
import Mathlib.Tactic.Module

/-!
# Reconstructing both signed quadric cycles from one vertical ruling

Both flips on the two-label plane are negation. Reversal is scheme
pushforward, including on arbitrary raw representatives. The abstract
sample formulas recover the original two cycles before rational equivalence.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricSampleCycles

open SchemeCycles SplitResidualProbes ToricTransport QuadricAlgebraicActions
open QuadricRulingPush QuadricRulingRepresentatives QuadricRulingTransport
open QuadricAlternatingLift ProjectiveLineProductChow ProjectiveLineProductChowFiberRealization
open ProjectiveLineProductGraph

local notation "R" => residual ℂ Bool
local notation "q" => rationalClassMap (dimensionFunction ℂ) 1

theorem raw_actions :
    Compatible ℂ R realize betti (fun _ ↦ -1) cyclePush :=
  fun _ hx _ hz ↦ ⟨fun t ↦ realize_flip t hx hz, realize_reverse hx hz⟩

theorem chow_actions :
    Compatible ℂ R ordinaryChowCycleClass betti (fun _ ↦ -1) push := by
  exact (compatible_quotient_iff ℂ R betti (fun _ ↦ -1) cyclePush q (fun _ ↦ -1) push
    (fun _ z ↦ map_neg q z) class_cyclePush ordinaryChowCycleClass
    (rationalClassMap_surjective _ _)).mp raw_actions

theorem stable_preimage :
    Stable ℂ (R ⊓ Submodule.comap betti (LinearMap.range ordinaryChowCycleClass)) :=
  stable_of_compatible ℂ R ordinaryChowCycleClass betti stable_residual chow_actions

/-- The geometric realization of the sample uses just the first ruling. -/
theorem vertical_realizes : realize vertical = betti (edge ℂ false true) := by
  rw [← cycle_edges.1, realize, LinearMap.comp_apply, cycle_class, chow_square]

theorem sample_quadratic :
    quadraticLift ℂ (fun _ ↦ -1) cyclePush (edge ℂ false true) false true vertical =
      cycle (quadratic ℂ false true) := by
  rw [cycle_quadratic]
  change (8 * symmetricReading ℂ false true (edge ℂ false true))⁻¹ •
    (differences (fun _ : Bool ↦ (-1 : Module.End ℚ RulingCycles)) false true vertical +
      cyclePush (differences (fun _ : Bool ↦ (-1 : Module.End ℚ RulingCycles)) false true vertical)) = _
  rw [QuadricPairReadings.edge_readings.2]
  simp only [differences, LinearMap.neg_apply, Module.End.one_apply, map_sub, map_neg]
  module

theorem sample_cubic :
    cubicLift ℂ (fun _ ↦ -1) cyclePush (edge ℂ false true) false true vertical =
      cycle (cubic ℂ false true) := by
  rw [cycle_cubic]
  change (8 * pairReading ℂ false true (edge ℂ false true))⁻¹ •
    (differences (fun _ : Bool ↦ (-1 : Module.End ℚ RulingCycles)) false true vertical -
      cyclePush (differences (fun _ : Bool ↦ (-1 : Module.End ℚ RulingCycles)) false true vertical)) = _
  rw [QuadricPairReadings.edge_readings.1]
  simp only [differences, LinearMap.neg_apply, Module.End.one_apply, map_sub, map_neg]
  module

/-- The argument also works for any realization with the same first
normalization and exchange law. It never inverts a cycle map. -/
theorem covers_of_vertical (c : Chow →ₗ[ℚ] ProjectiveLineProductBetti.ProductH2)
    (hv : c (q vertical) = betti (edge ℂ false true))
    (hex : ∀ a, c (push a) = swap (c a)) :
    Function.Surjective c := by
  have ha : Compatible ℂ R c betti (fun _ ↦ -1) push := by
    intro x hx a he
    constructor
    · intro t
      change c (-a) = _
      rw [map_neg, he]
      exact (betti_flip t hx).symm
    · rw [hex, he, betti_reverseMap hx]
  have hs := stable_of_compatible ℂ R c betti stable_residual ha
  have hr := SplitDiagonalAction.edge_mem_residual ℂ (by decide : false ≠ true)
  have h := (le_iff_fullSample ℂ R _ le_rfl stable_residual hs).mpr
    ⟨_, hr, ⟨hr, q vertical, hv⟩, edge_full⟩
  intro y
  obtain ⟨x,rfl⟩ := bettiEquiv.surjective y
  exact (h (QuadricSheetExchange.range_residual_eq.le x.property)).2

end HodgeConjecture.QuadricSampleCycles
