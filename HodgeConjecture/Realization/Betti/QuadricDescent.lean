module

public import HodgeConjecture.Realization.Betti.PinchDescent
public import HodgeConjecture.Realization.Betti.QuadricGraphNeighborhood
public import HodgeConjecture.Realization.Betti.QuadricMonodromy
public import HodgeConjecture.Realization.Betti.QuadricReflection
public import HodgeConjecture.Realization.Betti.SingularContractible
public import HodgeConjecture.Realization.Betti.SingularHomologyEvaluation

/-!
# Descent across the shrinking graph

The graph tested by the reflection formula is the real sphere on each
nonzero real slice. A degree-two class descends to the quotient exactly
when its restriction to that graph vanishes.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace HodgeConjecture.QuadricDescent

open CategoryTheory ProjectiveLineProductBetti ProjectiveLineProductGraph
open ProjectiveLineProductFiberSupportedClass (firstMap secondMap)
open ProjectiveLineBettiCohomology ProjectiveLineComplexPoints
open ProjectiveLineConjugation (pointMap)
open QuadricRulings QuadricVanishingSphere QuadricMonodromy QuadricReflection
open QuadricGraphNeighborhood (A closed_A exists_neighborhood)
open PinchDescent SingularCochains SingularHomologyEvaluation

theorem patch_represents {s : ℝ} (hs : s ≠ 0) (p : Point) :
    Represents s (patch s p) (graph pointMap p) := by
  have h : matrix s (patch s p) = pencilMatrix s (vanishing s p) := by
    simp [matrix, pencilMatrix, patch, mul_comm]
  refine ⟨(2 * (s : ℂ)) * (segre p (pointMap p)).trace⁻¹,
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hs))
      (inv_ne_zero (trace_segre_ne p)), ?_⟩
  have hg : coordinates (graph pointMap p) = (p, pointMap p) :=
    QuadricGraphNeighborhood.coordinates_graph p
  rw [coordinates_apply, Prod.mk.injEq] at hg
  rw [hg.1, hg.2, h, pencilMatrix_vanishing, projection, smul_smul]

theorem pinch_restrict (w : Cohomology (TopCat.of (Pinch A)) 2) :
    test pointMap (cohomologyPullback (pinch A) 2 w) = 0 := by
  let a : Line ⟶ TopCat.of Unit := TopCat.ofHom ⟨fun _ ↦ (), continuous_const⟩
  let b : TopCat.of Unit ⟶ TopCat.of (Pinch A) :=
    TopCat.ofHom ⟨fun _ ↦ pinch A (graph pointMap infinity), continuous_const⟩
  have he : graph pointMap ≫ pinch A = a ≫ b := by
    ext x : 1
    exact (pinch_eq_iff A _ _).mpr (Or.inr ⟨⟨x, rfl⟩, ⟨infinity, rfl⟩⟩)
  change h2Equiv (cohomologyPullback (graph pointMap) 2
    (cohomologyPullback (pinch A) 2 w)) = 0
  rw [← ModuleCat.comp_apply, ← cohomologyPullback_comp, he, cohomologyPullback_comp,
    ModuleCat.comp_apply,
    SingularContractible.cohomology_eq_zero Unit 2 (by decide) (cohomologyPullback b 2 w),
    map_zero, map_zero]

theorem pinch_image (z : ProductH2) :
    (∃ w, cohomologyPullback (pinch A) 2 w = z) ↔ test pointMap z = 0 := by
  constructor
  · rintro ⟨w,rfl⟩
    exact pinch_restrict w
  · intro hz
    obtain ⟨U,hU,ha,hu⟩ := exists_neighborhood z hz
    exact descends A closed_A U hU ha z hu

theorem pinch_invariant (z : ProductH2) :
    (∃ w, cohomologyPullback (pinch A) 2 w = z) ↔ monodromy z = z := by
  rw [pinch_image, monodromy_eq_swap, reflection, add_eq_left, smul_eq_zero,
    or_iff_left delta_ne_zero]

/-- A homeomorphic model of the quotient gives the same pullback image. -/
theorem image_of_pinch {Y : Type} [TopologicalSpace Y] (f : ProductSpace ⟶ TopCat.of Y)
    (e : Pinch A ≃ₜ Y) (he : ∀ x, e (pinch A x) = f x) (z : ProductH2) :
    (∃ w, cohomologyPullback f 2 w = z) ↔ test pointMap z = 0 := by
  have h : f = pinch A ≫ TopCat.ofHom ⟨e, e.continuous⟩ := by
    ext x : 1
    exact (he x).symm
  rw [← pinch_image, h, cohomologyPullback_comp]
  let i := SingularHomotopy.homeomorphIso e 2
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨i.hom w, rfl⟩
  · rintro ⟨w,rfl⟩
    refine ⟨i.inv w, ?_⟩
    change cohomologyPullback (pinch A) 2 (i.hom (i.inv w)) = _
    rw [← ModuleCat.comp_apply i.inv i.hom, i.inv_hom_id]
    rfl

/-- The full dual separates singular homology classes, even on a singular target. -/
theorem push_zero_iff {Y : TopCat.{0}} (f : ProductSpace ⟶ Y)
    (hf : ∀ z, (∃ w, cohomologyPullback f 2 w = z) ↔ test pointMap z = 0)
    (x : Homology ProductSpace 2) :
    push f 2 x = 0 ↔ ∀ z, test pointMap z = 0 → evaluation ProductSpace 2 z x = 0 := by
  constructor
  · intro h z hz
    obtain ⟨w,rfl⟩ := (hf z).mpr hz
    rw [natural, h, map_zero]
  · intro h
    apply SingularHomologyEvaluation.ext
    intro w
    rw [← natural, map_zero]
    exact h _ ((hf _).mp ⟨w,rfl⟩)

end HodgeConjecture.QuadricDescent

end
