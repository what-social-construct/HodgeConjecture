module

public import HodgeConjecture.Realization.Betti.QuadricRulingPush
public import HodgeConjecture.Realization.Betti.QuadricRulingRepresentatives
public import HodgeConjecture.Realization.Betti.QuadricSheetExchange
public import HodgeConjecture.Realization.Chow.SplitResidualObstruction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Geometric sheet transport and degeneration of the quadric probes

Take the full residual of split Chow pairs and project to their source.
The two coefficients give a raw rational cycle on the smooth product and
a supported Thom class. Exchanging the sheets transports both, before
any quotient by the image of algebraic cycles. Specialization to the cone
kills exactly the alternating line on the residual plane.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricRulingTransport

open CategoryTheory SchemeCycles QuadricCollision QuadricResidualPairs
open QuadricRulingRepresentatives QuadricRulingPush QuadricSheetExchange
open QuadricRulingHomology QuadricSpecialization QuadricComparison
open ProjectiveLineProductBetti ProjectiveLineProductGraph ProjectiveLineProductChow
open ProjectiveLineProductSpanning ProjectiveLineProductChowFiberRealization
open ProjectiveLineProductRulingSupport ProjectiveLineProductFiberPairedWitness
open ProjectiveLineConjugation (pointMap)
open QuadricReflection (delta delta_eq delta_ne_zero delta_pairing)
open SplitResidualProbes (edge quadratic cubic)
open SplitResidualObstruction

/-- Actual rational cycles, carried by the two zero fibers. -/
def cycle : Pairs →ₗ[ℚ] RulingCycles := cycleSection.comp coefficients

theorem cycle_class (x : Pairs) :
    rationalClassMap (dimensionFunction ℂ) 1 (cycle x) = chow x :=
  class_cycleSection _

theorem coordinates_betti (x : Pairs) : coordinateProbe (betti x) = coefficients x := by
  rw [betti_apply]
  exact coordinateProbe_section _

/-- The representative agrees with the existing paired witness for the
same Betti class, including at zero. -/
theorem cycle_betti (x : Pairs) : cycle x = fiberCycle (betti x) := by
  rw [← cycleSection_coordinates]
  exact congrArg cycleSection (coordinates_betti x).symm

theorem coefficients_exchange (x : Pairs) :
    coefficients (exchange x) = (coefficients x).swap := by
  rw [coefficients_apply, coefficients_apply, exchange_entries, exchange_entries]
  rfl

/-- Scheme pushforward transports the chosen cycle before rational equivalence. -/
theorem cycle_exchange (x : Pairs) : cycle (exchange x) = cyclePush (cycle x) := by
  rw [cycle, LinearMap.comp_apply, coefficients_exchange, LinearMap.comp_apply]
  exact (push_cycleSection _ _).symm

theorem chow_exchange (x : Pairs) : chow (exchange x) = push (chow x) := by
  rw [← cycle_class, cycle_exchange, class_cyclePush, cycle_class]

theorem lift_exchange (x : Pairs) : lift (exchange x) = swapSupported (lift x) := by
  rw [lift_apply, coefficients_exchange, lift_apply, map_add, map_smul, map_smul,
    swapSupported_firstLift, swapSupported_secondLift, add_comm]
  rfl

theorem betti_exchange (x : Pairs) : betti (exchange x) = swap (betti x) := by
  rw [← supported_square, lift_exchange, forget_swapSupported, supported_square]

/-- The raw representative is unique within the span of the two chosen
fibers. Other rationally equivalent cycles may have the same class. -/
theorem cycle_unique (x : Pairs) {z : RulingCycles} (hz : z ∈ LinearMap.range cycleSection) :
    ordinaryChowCycleClass (rationalClassMap (dimensionFunction ℂ) 1 z) = betti x ↔
      z = cycle x := by
  obtain ⟨ab,rfl⟩ := hz
  rw [chow_unique, class_cycleSection]
  exact fiberChowSection_injective.eq_iff.trans cycleSection_injective.eq_iff.symm

/-- Topological coverage by the residual alone, for an arbitrary proposed
cycle image. No surjectivity of a cycle map is used. -/
theorem covers {Z : Type*} [AddCommGroup Z] [Module ℚ Z] (cl : Z →ₗ[ℚ] ProductH2) :
    Covers ℂ cl betti ⊤ := by
  intro z _
  obtain ⟨x,rfl⟩ := bettiEquiv.surjective z
  apply Submodule.mem_sup_right
  rw [← range_residual_eq]
  exact ⟨x.val,x.property,rfl⟩

/-- Every image, including the two signed generators, has an explicit
algebraic representative. -/
theorem zero_obstruction (x : Pairs) :
    obstruction ℂ ordinaryChowCycleClass betti x = 0 :=
  (obstruction_eq_zero_iff ℂ _ _ x).mpr ⟨chow x,chow_square x⟩

theorem vanishes : Vanishes ℂ ordinaryChowCycleClass betti :=
  fun i j _ ↦ zero_obstruction (edge ℂ i j)

/-- The two distinct orientations give the original, independently
constructed Thom lifts. -/
theorem lift_edges :
    lift (edge ℂ false true) = firstLift ∧ lift (edge ℂ true false) = secondLift := by
  constructor <;> rw [lift_apply, coefficients_apply, SplitResidualProbes.edge_entries,
    SplitResidualProbes.edge_entries] <;> simp

theorem chow_edges :
    chow (edge ℂ false true) = firstZeroRationalChowClass ℂ ∧
    chow (edge ℂ true false) = secondZeroRationalChowClass ℂ := by
  constructor <;> rw [chow, LinearMap.comp_apply, coefficients_apply,
    SplitResidualProbes.edge_entries, SplitResidualProbes.edge_entries] <;> simp

/-- Ordered coefficients of the symmetric and alternating cycles. -/
theorem coefficients_off : coefficients off = (1,1) := by
  rw [coefficients_apply,off_entries,off_entries]
  norm_num

theorem coefficients_alt : coefficients alt = (1,-1) := by
  rw [coefficients_apply,alt_entries,alt_entries]
  norm_num

theorem betti_off : betti off = firstClass + secondClass := by
  rw [betti_apply,coefficients_off]
  simp

theorem betti_alt : betti alt = -delta := by
  rw [betti_apply,coefficients_alt,delta_eq,neg_sub]
  simp [sub_eq_add_neg]

theorem chow_quadratic :
    chow (quadratic ℂ false true) =
      -(firstZeroRationalChowClass ℂ + secondZeroRationalChowClass ℂ) := by
  rw [quadratic_eq_neg_off, off_eq_edges, map_neg, map_add, chow_edges.1, chow_edges.2]

theorem lift_quadratic :
    lift (quadratic ℂ false true) = -(firstLift + secondLift) := by
  rw [quadratic_eq_neg_off, off_eq_edges, map_neg, map_add, lift_edges.1, lift_edges.2]

theorem chow_cubic : chow (cubic ℂ false true) = signedRulings := by
  rw [SplitResidualProbes.cubic_eq ℂ (by decide : false ≠ true), map_sub,
    chow_edges.1, chow_edges.2, signedRulings]

theorem lift_cubic : lift (cubic ℂ false true) = secondLift - firstLift := by
  rw [SplitResidualProbes.cubic_eq ℂ (by decide : false ≠ true), map_sub,
    lift_edges.1, lift_edges.2]

theorem betti_cubic : betti (cubic ℂ false true) = delta := by
  rw [cubic_eq_neg_alt,map_neg,betti_alt,neg_neg]

theorem betti_quadratic : betti (quadratic ℂ false true) = -(firstClass + secondClass) := by
  rw [quadratic_eq_neg_off,map_neg,betti_off]

theorem cubic_graph_test : test pointMap (betti (cubic ℂ false true)) = -2 := by
  rw [betti_cubic,delta_pairing]

/-- Actual singular homology on the smooth fiber and its contraction. -/
theorem cubic_vanishing_cycle : rulings (betti (cubic ℂ false true)) = vanishingCycle := by
  rw [betti_cubic,rulings_delta]

theorem cubic_specialization :
    rulings (betti (cubic ℂ false true)) ≠ 0 ∧ sp (rulings (betti (cubic ℂ false true))) = 0 := by
  rw [cubic_vanishing_cycle]
  exact ⟨vanishingCycle_ne_zero,sp_vanishingCycle⟩

theorem quadratic_specialization :
    sp (rulings (betti (quadratic ℂ false true))) ≠ 0 := by
  rw [Ne, specialize_zero_iff, betti_quadratic]
  simp

/-- An exact criterion on the full residual plane. -/
theorem specialization_iff_alternating {x : Pairs} (hx : x ∈ Plane) :
    sp (rulings (betti x)) = 0 ↔ reversePair x = -x := by
  change specialize (betti x) = 0 ↔ _
  rw [← LinearMap.mem_ker, specialize_kernel, reversePair_neg_iff hx,
    Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨-a,?_⟩
    have h : betti (-a • alt) = betti x := by
      rw [map_smul,betti_alt,neg_smul,smul_neg,neg_neg,ha]
    have e := congrArg (fun z ↦ (bettiEquiv.symm z).val) h
    change (bettiEquiv.symm (betti (-a • alt))).val = (bettiEquiv.symm (betti x)).val at e
    rwa [recover_betti, recover_betti, map_smul, residual_alt, (residual_fixed_iff x).mpr hx] at e
  · rintro ⟨a,rfl⟩
    exact ⟨-a,by rw [map_smul, betti_alt, smul_neg, neg_smul]⟩

/-- The original graph residual followed by realization is twice the
alternating projection. It loses the invariant contribution. -/
theorem betti_graph_residual (z : ProductH2) :
    betti (residual (tests z)) = (2 : ℚ) • InvolutionSplitting.sign swap z := by
  rw [residual_tests, map_smul, betti_alt, QuadricReflection.sign_formula]
  module

/-- The old graph-test residual alone sees only the alternating line.
The missing symmetric coefficient is half the diagonal test. -/
def fromGraphs (z : ProductH2) : Pairs :=
  (1 / 2 : ℚ) • (test (𝟙 Line) z • off + residual (tests z))

theorem fromGraphs_mem (z : ProductH2) : fromGraphs z ∈ Plane := by
  rw [← residual_fixed_iff, fromGraphs, residual_tests, map_smul, map_add,
    map_smul, map_smul, residual_off, residual_alt]

theorem fromGraphs_coefficients (z : ProductH2) :
    coefficients (fromGraphs z) = coordinateProbe z := by
  rw [fromGraphs,residual_tests,map_smul,map_add,map_smul,map_smul,
    coefficients_off,coefficients_alt,test_diagonal,test_conj]
  apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    smul_eq_mul] <;> ring

theorem realize_fromGraphs (z : ProductH2) : betti (fromGraphs z) = z := by
  apply coordinateProbe_injective
  rw [coordinates_betti,fromGraphs_coefficients]

theorem fromGraphs_betti (x : Pairs) : fromGraphs (betti x) = residual x := by
  have h := recover_betti (fromGraphs (betti x))
  rw [realize_fromGraphs,recover_betti,(residual_fixed_iff _).mpr (fromGraphs_mem _)] at h
  exact h.symm

theorem cycle_fromGraphs (z : ProductH2) : cycle (fromGraphs z) = fiberCycle z := by
  rw [cycle_betti, realize_fromGraphs]

end HodgeConjecture.QuadricRulingTransport
