module

public import HodgeConjecture.Correspondence.GraphProjectionDegree
public import HodgeConjecture.Realization.QuadricExchangeGraph
public import HodgeConjecture.Realization.QuadricIncidenceComparison
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

/-!
# Graph cycles for the independent ruling signs

Use the convention that the graph (id,g) acts by pullback on Betti
cohomology. Evaluate combinations of the diagonal and the retraction
graph by their two raw coefficients. The action on X respects rational
equivalence. Descent with respect to relations on X × X is another
question, reduced below to independence in the pair Chow group.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricGraphOperators

open AlgebraicGeometry CategoryTheory SchemeCycles SchemeCorrespondence
open EndomorphismGraph QuadricExchangeGraph QuadricRetraction QuadricIncidenceComparison
open ProjectiveLineProductBetti ProjectiveLineProductSpanning ProjectiveLineProductGraph
open ProjectiveLineProductChow ProjectiveLineProductChowFiberRealization

local notation "Z" => PairCycles f ℂ (𝟙 _)
local notation "C" => PairChow f ℂ (𝟙 _)
local notation "q" => rationalClassMap (dimensionFunction ℂ) 1
local notation "Q" => rationalClassMap (graphPairDimensionFunction ℂ f (𝟙 _))
  (graphChowDimension ℂ f (𝟙 _))

theorem retraction_ne_id : r ≠ 𝟙 _ := by
  intro h
  have hs := betti_second
  change (SchemeBetti.pullback r r_over 2) secondClass = 0 at hs
  simp only [h, SchemeBetti.pullback_id] at hs
  change secondClass = 0 at hs
  exact lineGenerator_ne_zero (by rw [← secondProbe_secondClass, hs, map_zero])

def retractionCycle : Z := cycle f r r_over ℂ (𝟙 _)

def retractionClass : C := EndomorphismGraph.chow f r r_over ℂ (𝟙 _)

theorem class_retractionCycle : Q retractionCycle = retractionClass := rfl

theorem raw_independent : Function.Injective (pair diagonalCycle retractionCycle) :=
  cycle_pair_injective f (𝟙 _) (Category.id_comp f) ℂ (𝟙 _) r_over retraction_ne_id.symm

/-- The cycle giving independent multipliers a,b on the two ruling classes. -/
def weightedCycle (a b : ℚ) : Z := b • diagonalCycle + (a - b) • retractionCycle

theorem class_weightedCycle (a b : ℚ) :
    Q (weightedCycle a b) = b • diagonalClass + (a - b) • retractionClass := by
  rw [weightedCycle, map_add, map_smul, map_smul, class_retractionCycle, class_diagonalCycle]

/-- Only used on the span of the two graphs. Other integral supports
are ignored by these two coefficient readings. -/
def evaluate (z : Z) : CycleOperators.actions q ordinaryChowCycleClass :=
  coefficient f (𝟙 _) (Category.id_comp f) ℂ (𝟙 _) z •
    (1 : CycleOperators.actions q ordinaryChowCycleClass) +
    coefficient f r r_over ℂ (𝟙 _) z • projector

theorem evaluate_weighted (a b : ℚ) : evaluate (weightedCycle a b) = weights a b := by
  have hi : diagonalCycle = cycle f (𝟙 _) (Category.id_comp f) ℂ (𝟙 _) := rfl
  rw [evaluate, weightedCycle, hi, retractionCycle]
  simp only [map_add, map_smul, coefficient_self, smul_eq_mul, mul_one,
    coefficient_other f r r_over ℂ (𝟙 _) (Category.id_comp f) retraction_ne_id,
    coefficient_other f (𝟙 _) (Category.id_comp f) ℂ (𝟙 _) r_over retraction_ne_id.symm,
    mul_zero, add_zero, zero_add, weights]

theorem evaluate_reflection :
    evaluate (diagonalCycle - (2 : ℚ) • retractionCycle) = QuadricRetraction.flip := by
  rw [← weights_flip, ← evaluate_weighted, weightedCycle]
  congr 1
  module

theorem evaluate_product (a b c d : ℚ) :
    evaluate (weightedCycle a b) * evaluate (weightedCycle c d) =
      evaluate (weightedCycle (a*c) (b*d)) := by
  rw [evaluate_weighted, evaluate_weighted, evaluate_weighted, weights_mul]

/-- Even the geometric factor swap together with the identity cannot
supply this reflection. Compare the two diagonal entries. -/
theorem outside_swap_span :
    ¬ ∃ a b : ℚ, QuadricRetraction.flip.val.2.2 =
      a • (1 : Module.End ℚ ProductH2) + b • swap := by
  rintro ⟨a,b,h⟩
  have h₁ := congrArg (fun z ↦ lineCoordinate (firstProbe z)) flip_first
  have h₂ := congrArg (fun z ↦ lineCoordinate (secondProbe z)) flip_second
  simp only [h, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, swap_first,
    swap_second, map_add, map_smul, map_neg, firstProbe_firstClass, secondProbe_secondClass,
    firstProbe_secondClass, secondProbe_firstClass, lineCoordinate_generator,
    smul_zero, add_zero, smul_eq_mul, mul_one] at h₁ h₂
  norm_num [h₂] at h₁

theorem betti_independent :
    Function.Injective (pair (1 : Module.End ℚ ProductH2) betti) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨a,b⟩ h
  rw [pair_apply] at h
  have hs := congrArg (fun T : Module.End ℚ ProductH2 ↦ lineCoordinate (secondProbe (T secondClass))) h
  have hf := congrArg (fun T : Module.End ℚ ProductH2 ↦ lineCoordinate (firstProbe (T firstClass))) h
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, betti_first,
    betti_second, map_add, map_smul, firstProbe_firstClass, secondProbe_secondClass,
    lineCoordinate_generator, LinearMap.zero_apply, smul_zero, map_zero, add_zero,
    smul_eq_mul, mul_one] at hs hf
  rw [hs, zero_add] at hf
  exact Prod.ext hs hf

/-- This only prescribes the map on the span of the two displayed classes. -/
theorem descent_iff :
    (∃ E : C →ₗ[ℚ] Module.End ℚ ProductH2, E diagonalClass = 1 ∧ E retractionClass = betti) ↔
      ∀ a b : ℚ, a • diagonalCycle + b • retractionCycle ∈ LinearMap.ker Q →
        a = 0 ∧ b = 0 :=
  (evaluation_iff _ _ _ _ betti_independent).trans (quotient_iff Q diagonalCycle retractionCycle)

theorem descended_weighted (E : C →ₗ[ℚ] Module.End ℚ ProductH2)
    (h₁ : E diagonalClass = 1) (hr : E retractionClass = betti) (a b : ℚ) :
    E (Q (weightedCycle a b)) = (evaluate (weightedCycle a b)).val.2.2 := by
  rw [class_weightedCycle, map_add, map_smul, map_smul, h₁, hr, evaluate_weighted]
  rfl

open CategoryTheory.Limits GraphProjectionDegree

local notation "δ" => graphPairDimensionFunction ℂ f (𝟙 _)
local notation "n" => graphChowDimension ℂ f (𝟙 _)

/-- A degree test extending the two-graph action. No assertion is made
about correspondence action on other integral supports. -/
def byDegrees (z : Z) : CycleOperators.actions q ordinaryChowCycleClass :=
  weights (reading (pullback.fst f f) δ n z) (reading (pullback.snd f f) δ n z)

theorem degrees_weighted (a b : ℚ) :
    reading (pullback.fst f f) δ n (weightedCycle a b) = a ∧
    reading (pullback.snd f f) δ n (weightedCycle a b) = b := by
  have hi : diagonalCycle = cycle f (𝟙 _) (Category.id_comp f) ℂ (𝟙 _) := rfl
  simp only [weightedCycle, hi, retractionCycle, map_add, map_smul, reading_cycle,
    graph_fst, graph_snd_iso f (𝟙 _), graph_snd_retraction f r r_over r_comp retraction_ne_id,
    smul_eq_mul, mul_one, mul_zero, add_zero, add_sub_cancel, and_self]

theorem degrees_agree (a b : ℚ) :
    byDegrees (weightedCycle a b) = evaluate (weightedCycle a b) := by
  rw [byDegrees, (degrees_weighted a b).1, (degrees_weighted a b).2, evaluate_weighted]

/-- On arbitrary raw cycles, well-definedness of this specific extension
is equivalent to a single principal-relation identity. -/
theorem degrees_descend_iff :
    (∀ z w : Z, Q z = Q w → byDegrees z = byDegrees w) ↔
      KillsPrincipal (pullback.fst f f) δ n := by
  constructor
  · intro he d
    have hh := he _ 0 ((rationalClassMap_principalRelation δ n d).trans (map_zero Q).symm)
    have ha := congrArg (fun T : CycleOperators.actions q ordinaryChowCycleClass ↦
      lineCoordinate (firstProbe (T.val.2.2 firstClass))) hh
    simpa only [byDegrees, weights_first, map_smul, firstProbe_firstClass,
      lineCoordinate_generator, smul_eq_mul, mul_one, map_zero] using ha
  · intro h z w hzw
    obtain ⟨D,hD⟩ := (descends_iff _ _ _).mpr h
    obtain ⟨E,hE⟩ := (descends_iff _ _ _).mpr (killsPrincipal_snd f ℂ (𝟙 _) h)
    rw [byDegrees, byDegrees, ← hD, ← hD, ← hE, ← hE, hzw]

theorem separated_of_fst (h : KillsPrincipal (pullback.fst f f) δ n) :
    Function.Injective (pair diagonalClass retractionClass) :=
  independent_of_fst f r r_over ℂ (𝟙 _) r_comp retraction_ne_id h

/-- Each label has a raw graph representative for its comparison square. -/
theorem graph_flip {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
    (hij : i ≠ j) (hjk : j ≠ k) (t : I) (x : SplitChowCorrespondence.EndAlgebra ℂ I) :
    (evaluate (weightedCycle (weight i j t) (weight j k t))).val.2.2
      (comparison i j k x) =
      comparison i j k (SplitChowCorrespondence.action ℂ (ToricTransport.flipCorrespondence ℂ t) x) := by
  rw [evaluate_weighted, ToricTransport.action_flipCorrespondence]
  exact intertwines hij hjk t x

end HodgeConjecture.QuadricGraphOperators
