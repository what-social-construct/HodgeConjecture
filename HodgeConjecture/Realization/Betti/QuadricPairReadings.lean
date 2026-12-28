module

public import HodgeConjecture.Realization.Betti.QuadricAlternatingLift
public import HodgeConjecture.Realization.Chow.ToricReadingDescent
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Toric pair readings on the smooth quadric

On arbitrary split Chow inputs the two readings are normalized restrictions
to the conjugation graph and the diagonal. They distinguish Betti images
even though the original input may have a diagonal component.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricPairReadings

open CategoryTheory ProjectiveLineProductBetti ProjectiveLineProductGraph
open ProjectiveLineConjugation (pointMap)
open QuadricCollision (Pairs)
open QuadricRulingRepresentatives QuadricRulingTransport QuadricRulingPush
open QuadricSpecialization QuadricAlternatingLift SplitResidualProbes

theorem conjugation_graph (x : Pairs) :
    test pointMap (betti x) = -2 * pairReading ℂ false true x := by
  rw [test_conj, coordinates_betti, coefficients_apply, pairReading_apply]
  dsimp only
  ring

theorem diagonal_graph (x : Pairs) :
    test (𝟙 Line) (betti x) = -2 * symmetricReading ℂ false true x := by
  rw [test_diagonal, coordinates_betti, coefficients_apply, symmetricReading_apply]
  dsimp only
  ring

theorem betti_eq_iff (x y : Pairs) :
    betti x = betti y ↔
      symmetricReading ℂ false true x = symmetricReading ℂ false true y ∧
      pairReading ℂ false true x = pairReading ℂ false true y := by
  rw [← graph_tests_injective.eq_iff]
  simp only [Prod.mk.injEq, diagonal_graph, conjugation_graph,
    mul_right_inj' (by norm_num : (-2 : ℚ) ≠ 0)]

theorem fixed_iff (x : Pairs) :
    swap (betti x) = betti x ↔ pairReading ℂ false true x = 0 := by
  rw [← mul_eq_zero_iff_left (by norm_num : (-2 : ℚ) ≠ 0), ← conjugation_graph]
  refine ⟨fun h ↦ ?_, detect _⟩
  have he := QuadricResidualProbe.conjugation_swap (betti x)
  rw [h] at he
  exact neg_eq_self.mp he.symm

theorem specialize_iff (x : Pairs) :
    specialize (betti x) = 0 ↔ symmetricReading ℂ false true x = 0 := by
  rw [← mul_eq_zero_iff_left (by norm_num : (-2 : ℚ) ≠ 0), ← diagonal_graph]
  exact specialize_zero_iff _

/-- The alternating coefficient already recovers the raw signed cycle. -/
theorem representative_eq (x : Pairs) :
    representative (betti x) = pairReading ℂ false true x • (cyclePush vertical - vertical) := by
  rw [representative, ExchangeReadings.onePair_apply, vertical_reading, conjugation_graph]
  module

theorem edge_readings :
    pairReading ℂ false true (edge ℂ false true) = -1 / 2 ∧
    symmetricReading ℂ false true (edge ℂ false true) = -1 / 2 := by
  rw [pairReading_apply, symmetricReading_apply, edge_entries, edge_entries]
  norm_num

theorem stable_kernel : Stable ℂ (Plane ⊓ LinearMap.ker betti) := by
  have h : Plane ⊓ LinearMap.ker betti = ⊥ := by
    apply eq_bot_iff.mpr
    rintro x ⟨hx,he⟩
    have hz : (⟨x,hx⟩ : Plane) = 0 := by
      apply bettiEquiv.injective
      rw [map_zero, bettiEquiv_apply]
      exact he
    exact congrArg Subtype.val hz
  rw [h]
  constructor
  · intro t x hx
    rw [show x = 0 from hx, map_zero]
    exact Submodule.zero_mem _
  · intro x hx
    rw [show x = 0 from hx, map_zero]
    exact Submodule.zero_mem _

/-- On all of H² the descended operator is geometric factor exchange. -/
theorem exchange_eq : ToricDetection.exchange ℂ Plane betti = swap := by
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := bettiEquiv.surjective z
  rw [bettiEquiv_apply, ToricDetection.exchange_apply ℂ Plane betti
    QuadricSheetExchange.range_residual_eq.le stable_kernel x.property]
  exact betti_reverse x.val

/-- The descended coordinate is the normalized graph restriction on
the entire Betti group, independent of the section used to define it. -/
theorem descended_reading (z : ProductH2) :
    ToricDetection.readings ℂ Plane betti z false true = -test pointMap z / 2 := by
  obtain ⟨x,rfl⟩ := bettiEquiv.surjective z
  have hc : betti (cubic ℂ false true) ≠ 0 := by
    rw [betti_cubic]
    exact QuadricReflection.delta_ne_zero
  rw [bettiEquiv_apply, ToricDetection.readings_of_ne_zero ℂ Plane betti
    QuadricSheetExchange.range_residual_eq.le stable_kernel (by decide : false ≠ true) hc
    x.property, conjugation_graph]
  ring

end HodgeConjecture.QuadricPairReadings
