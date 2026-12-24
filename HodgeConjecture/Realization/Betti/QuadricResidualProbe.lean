module

public import HodgeConjecture.LinearAlgebra.InvolutionSplitting
public import HodgeConjecture.Realization.Betti.QuadricResidualSupport
import Mathlib.Tactic.Ring

/-!
# Recover the sign part from one graph

First pull the swap through the two graphs. This gives the two test
identities for arbitrary classes. Only the last step, lifting the sign
part, uses a generator of one affine chart and the overlap calculation.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace HodgeConjecture.QuadricResidualProbe

open CategoryTheory ProjectiveLineProductBetti ProjectiveLineProductGraph
open ProjectiveLineComplexPoints ProjectiveLineProductComplexPoints ProjectiveLineBettiCohomology
open ProjectiveLineProductFiberSupportedClass (firstMap secondMap)
open ProjectiveLineConjugation (pointMap pointMap_involutive cohomologyPullback_conj)
open ProjectiveLineProductRulingSupport ProjectiveLineProductChowFiberRealization
open SingularCochains InvolutionSplitting

private theorem projections_ext {f g : Line ⟶ ProductSpace}
    (h₁ : f ≫ firstMap = g ≫ firstMap) (h₂ : f ≫ secondMap = g ≫ secondMap) : f = g := by
  let E := pointsHomeomorph.trans (canonicalHomeomorph.symm.prodCongr canonicalHomeomorph.symm)
  ext p : 1
  apply E.injective
  exact Prod.ext (congrArg (fun k : Line ⟶ Line ↦ k p) h₁)
    (congrArg (fun k : Line ⟶ Line ↦ k p) h₂)

theorem swap_graph (f : Line ⟶ Line) (hf : f ≫ f = 𝟙 Line) :
    graph f ≫ swapMap = f ≫ graph f := by
  apply projections_ext
  · rw [Category.assoc, swapMap_firstMap, graph_second, Category.assoc, graph_first,
      Category.comp_id]
  · rw [Category.assoc, swapMap_secondMap, graph_first, Category.assoc, graph_second, hf]

theorem diagonal_swap (z : ProductH2) : test (𝟙 Line) (swap z) = test (𝟙 Line) z := by
  have h : graph (𝟙 Line) ≫ swapMap = graph (𝟙 Line) := by
    rw [swap_graph (𝟙 Line) (Category.id_comp _), Category.id_comp]
  change h2Equiv (cohomologyPullback (graph (𝟙 Line)) 2
    (cohomologyPullback swapMap 2 z)) = _
  rw [← ModuleCat.comp_apply, ← cohomologyPullback_comp, h]
  rfl

theorem conjugation_swap (z : ProductH2) : test pointMap (swap z) = -test pointMap z := by
  have h : pointMap ≫ pointMap = 𝟙 Line := by
    ext p : 1
    exact pointMap_involutive p
  change h2Equiv (cohomologyPullback (graph pointMap) 2
    (cohomologyPullback swapMap 2 z)) = _
  rw [← ModuleCat.comp_apply, ← cohomologyPullback_comp, swap_graph pointMap h,
    cohomologyPullback_comp, ModuleCat.comp_apply, cohomologyPullback_conj, map_neg]
  rfl

theorem diagonal_sign (z : ProductH2) : test (𝟙 Line) (sign swap z) = 0 := by
  rw [InvolutionSplitting.sign_apply, map_smul, map_sub, diagonal_swap, sub_self, smul_zero]

theorem conjugation_sign (z : ProductH2) : test pointMap (sign swap z) = test pointMap z := by
  rw [InvolutionSplitting.sign_apply, map_smul, map_sub, conjugation_swap, smul_eq_mul]
  ring

theorem anti_sign (z : ProductH2) : swap (sign swap z) = -sign swap z := by
  rw [InvolutionSplitting.sign_apply, map_smul, map_sub, swap_involutive z,
    ← smul_neg, neg_sub]

/-- This is a consequence of the local detection lemma, with no global spanning input. -/
theorem sign_from_chart (z : ProductH2) :
    sign swap z = (-test pointMap z / 2) • (secondClass - firstClass) := by
  simpa only [conjugation_sign] using QuadricResidualSupport.anti_formula _ (anti_sign z)

/-- Equality of these probes is exactly equality of the sign components. -/
theorem probe_iff (z w : ProductH2) :
    test pointMap z = test pointMap w ↔ sign swap z = sign swap w := by
  constructor
  · intro h
    rw [sign_from_chart, sign_from_chart w, h]
  · intro h
    rw [← conjugation_sign z, ← conjugation_sign w, h]

/-- The signed pair of supported Thom classes realizes the projector. -/
theorem supported (z : ProductH2) :
    SingularSupports.forget ProductSpace F 2
      ((-test pointMap z / 2) • (secondLift - firstLift)) = sign swap z := by
  rw [map_smul, map_sub, forget_secondLift, forget_firstLift, sign_from_chart]

/-- An algebraic representative is a consequence of local detection. -/
theorem chow (z : ProductH2) :
    ordinaryChowCycleClass ((-test pointMap z / 2) • signedRulings) = sign swap z := by
  rw [map_smul, realize_signedRulings, sign_from_chart]

end HodgeConjecture.QuadricResidualProbe

end
