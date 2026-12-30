module

public import HodgeConjecture.Correspondence.QuadricGenericFiber
public import HodgeConjecture.Realization.QuadricGraphOperators
import Mathlib.Tactic.Module

/-!
# The two projection degrees on the Chow group of the quadric square

The diagonal and the retraction give a section of the two degrees.
The resulting operator agrees with the prescribed action on this
summand. On the residual kernel it is zero by construction.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricGraphDescent

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeCycles SchemeCorrespondence
open GraphProjectionDegree EndomorphismGraph QuadricExchangeGraph QuadricRetraction
open QuadricGraphOperators QuadricIncidenceComparison ProjectiveLineProductBetti
open ProjectiveLineProductChow ProjectiveLineProductChowFiberRealization

local notation "Z" => PairCycles f ℂ (𝟙 _)
local notation "C" => PairChow f ℂ (𝟙 _)
local notation "q" => rationalClassMap (dimensionFunction ℂ) 1
local notation "δ" => graphPairDimensionFunction ℂ f (𝟙 _)
local notation "n" => graphChowDimension ℂ f (𝟙 _)
local notation "Q" => rationalClassMap δ n
local notation "Ops" => CycleOperators.actions q ordinaryChowCycleClass

theorem separated : Function.Injective (pair diagonalClass retractionClass) :=
  separated_of_fst (QuadricGenericFiber.killsPrincipal_fst ℂ)

theorem degrees_descend (z w : Z) (h : Q z = Q w) : byDegrees z = byDegrees w :=
  degrees_descend_iff.mpr (QuadricGenericFiber.killsPrincipal_fst ℂ) z w h

/-- Both linear readings on pair Chow classes. -/
def degrees : C →ₗ[ℚ] ℚ × ℚ :=
  ((descends_iff _ _ _).mpr (QuadricGenericFiber.killsPrincipal_fst ℂ)).choose.prod
    ((descends_iff _ _ _).mpr (QuadricGenericFiber.killsPrincipal_snd ℂ)).choose

theorem degrees_class (z : Z) :
    degrees (Q z) = (reading (pullback.fst f f) δ n z, reading (pullback.snd f f) δ n z) :=
  Prod.ext (((descends_iff _ _ _).mpr (QuadricGenericFiber.killsPrincipal_fst ℂ)).choose_spec z)
    (((descends_iff _ _ _).mpr (QuadricGenericFiber.killsPrincipal_snd ℂ)).choose_spec z)

/-- The section selected by the retraction onto the first ruling. -/
def graphSection : ℚ × ℚ →ₗ[ℚ] C := pair retractionClass (diagonalClass - retractionClass)

theorem graphSection_apply (a b : ℚ) :
    graphSection (a, b) = Q (weightedCycle a b) := by
  rw [graphSection, pair_apply, class_weightedCycle]
  module

@[simp]
theorem degrees_section (p : ℚ × ℚ) : degrees (graphSection p) = p := by
  obtain ⟨a,b⟩ := p
  rw [graphSection_apply, degrees_class, (degrees_weighted a b).1, (degrees_weighted a b).2]

/-- The complementary term consists exactly of classes invisible to
both projections. Its vanishing is not required. -/
def decompose : C ≃ₗ[ℚ] (ℚ × ℚ) × LinearMap.ker degrees where
  toFun z := (degrees z, ⟨z - graphSection (degrees z), by
    rw [LinearMap.mem_ker, map_sub, degrees_section, sub_self]⟩)
  invFun p := p.2.val + graphSection p.1
  left_inv z := sub_add_cancel _ _
  right_inv p := by
    have h : degrees (p.2.val + graphSection p.1) = p.1 := by
      rw [map_add, LinearMap.map_coe_ker, zero_add, degrees_section]
    refine Prod.ext h (Subtype.ext ?_)
    change p.2.val + graphSection p.1 - graphSection (degrees (p.2.val + graphSection p.1)) = p.2.val
    rw [h, add_sub_cancel_right]
  map_add' z w := Prod.ext (map_add degrees z w) (Subtype.ext (by
    change z + w - graphSection (degrees (z + w)) =
      z - graphSection (degrees z) + (w - graphSection (degrees w))
    rw [map_add, map_add]
    abel))
  map_smul' a z := Prod.ext (map_smul degrees a z) (Subtype.ext (by
    change a • z - graphSection (degrees (a • z)) = a • (z - graphSection (degrees z))
    rw [map_smul, map_smul, smul_sub]))

/-- An extension by the projection degrees to all Chow classes of the pair. -/
def byClass : C →ₗ[ℚ] Ops :=
  let a := (LinearMap.fst ℚ ℚ ℚ).comp degrees
  let b := (LinearMap.snd ℚ ℚ ℚ).comp degrees
  (LinearMap.toSpanSingleton ℚ _ (1 : Ops)).comp b +
    (LinearMap.toSpanSingleton ℚ _ projector).comp (a - b)

theorem byClass_apply (z : C) : byClass z = weights (degrees z).1 (degrees z).2 := rfl

theorem byClass_class (z : Z) : byClass (Q z) = byDegrees z := by
  rw [byClass_apply, degrees_class]
  rfl

theorem byClass_weighted (a b : ℚ) :
    byClass (Q (weightedCycle a b)) = weights a b := by
  rw [byClass_class, degrees_agree, evaluate_weighted]

theorem byClass_reflection :
    byClass (diagonalClass - (2 : ℚ) • retractionClass) = QuadricRetraction.flip := by
  have he := byClass_weighted (-1) 1
  rw [class_weightedCycle, one_smul, weights_flip, show (-1 : ℚ) - 1 = -2 by norm_num,
    neg_smul, ← sub_eq_add_neg] at he
  exact he

theorem class_flip {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
    (hij : i ≠ j) (hjk : j ≠ k) (t : I) (x : SplitChowCorrespondence.EndAlgebra ℂ I) :
    (byClass (graphSection (weight i j t, weight j k t))).val.2.2 (comparison i j k x) =
      comparison i j k (SplitChowCorrespondence.action ℂ (ToricTransport.flipCorrespondence ℂ t) x) := by
  rw [graphSection_apply, byClass_class, degrees_agree]
  exact graph_flip hij hjk t x

/-- Both legs of an automorphism graph have degree one. -/
theorem degrees_automorphism (σ : DeckTransformation f) :
    degrees (graphChowClass ℂ f (𝟙 _) σ) = (1, 1) := by
  rw [← chow_deck, EndomorphismGraph.chow, degrees_class, reading_cycle, reading_cycle,
    graph_fst, graph_snd_iso]

/-- The extension forgets the difference between exchange and the diagonal. -/
theorem exchange_difference_mem_ker :
    exchangeClass - diagonalClass ∈ LinearMap.ker degrees := by
  rw [LinearMap.mem_ker, map_sub, exchangeClass, diagonalClass, degrees_automorphism,
    degrees_automorphism, sub_self]

theorem byClass_exchange : byClass exchangeClass = 1 := by
  rw [byClass_apply, exchangeClass, degrees_automorphism]
  exact weights_one

end HodgeConjecture.QuadricGraphDescent
