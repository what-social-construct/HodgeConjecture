module

public import HodgeConjecture.Realization.Chow.ToricSupportedComparison
public import HodgeConjecture.Realization.Betti.Examples.ProjectiveLineReciprocal
public import HodgeConjecture.Realization.Betti.ProjectiveLineSupportedPoint

/-!
# Degree-two tests on a projective line

A map of the complex projective line into the toric point space that
intertwines inversion and transposition gives a transpose-invariant
pullback in degree two. Its value on a class with support is computed
by comparing the supported pullback with a point Gysin class modulo
the boundary of the complement. The map and local comparison are inputs.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ToricLineTest

open CategoryTheory ToricSupportedComparison SingularCochains SingularSupports
open ProjectiveLineComplexPoints ProjectiveLineBettiCohomology

variable {I : Type} [DecidableEq I]
  (g : ProjectiveLineReciprocal.space ⟶ SingularSupports.space (DiagonalToric.Point I))

/-- It suffices to intertwine the two maps up to homotopy. -/
theorem pullback_swap_of_homotopy
    (hg : TopCat.Homotopy (g ≫ swap I) (ProjectiveLineReciprocal.reciprocalMap ≫ g))
    (u : Betti I 2) :
    cohomologyPullback g 2 (cohomologyPullback (swap I) 2 u) = cohomologyPullback g 2 u := by
  have h := SingularHomotopy.cohomologyPullback_eq_of_homotopy hg 2
  rw [cohomologyPullback_comp, cohomologyPullback_comp,
    ProjectiveLineReciprocal.cohomologyPullback_reciprocal_two, Category.comp_id] at h
  exact congrArg (fun f ↦ f u) h

/-- Compactified inversion acts by +1 in degree two. -/
theorem pullback_swap (hg : g ≫ swap I = ProjectiveLineReciprocal.reciprocalMap ≫ g)
    (u : Betti I 2) :
    cohomologyPullback g 2 (cohomologyPullback (swap I) 2 u) = cohomologyPullback g 2 u := by
  apply pullback_swap_of_homotopy g _ u
  rw [hg]
  exact TopCat.Homotopy.refl _

variable {A : Set (DiagonalToric.Point I)} {F : Set Point} {p : Point}

/-- Extend the actual normal-chart Gysin class of a point to the test support. -/
def pointClass (hp : p ∈ F) : Supported Point F 2 :=
  extension Point (Set.singleton_subset_iff.mpr hp) 2
    (ProjectiveLineSupportedPoint.supportedGysin p (ProjectiveLineSupportedPoint.pointUnit p))

theorem forget_pointClass (hp : p ∈ F) :
    forget Point F 2 (pointClass hp) = coverGenerator := by
  rw [pointClass, ← LinearMap.comp_apply, extension_forget]
  exact ProjectiveLineSupportedPoint.gysin_pointUnit p

/-- The absolute pullback has coefficient `d` precisely when the local
comparison with `d` times the supported point holds modulo a boundary. -/
theorem pullback_eq_iff_point_mod_residue (h : g ⁻¹' A ⊆ F)
    (z : Supported _ A 2) (hp : p ∈ F) (d : ℚ) :
    cohomologyPullback g 2 (forget _ A 2 z) = d • coverGenerator ↔
      SingularSupportsPullback.pullback g h 2 z - d • pointClass hp ∈
        LinearMap.range (residue Point F 1) := by
  have hn := LinearMap.congr_fun (SingularSupportsPullback.pullback_forget g h 2) z
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hn
  rw [LinearMap.mem_range, exists_residue_iff, map_sub, map_smul,
    forget_pointClass, hn, sub_eq_zero]

theorem pullback_ne_zero_of_point_mod_residue (h : g ⁻¹' A ⊆ F)
    (z : Supported _ A 2) (hp : p ∈ F) {d : ℚ} (hd : d ≠ 0)
    (he : SingularSupportsPullback.pullback g h 2 z - d • pointClass hp ∈
      LinearMap.range (residue Point F 1)) :
    cohomologyPullback g 2 (forget _ A 2 z) ≠ 0 := by
  rw [(pullback_eq_iff_point_mod_residue g h z hp d).mpr he]
  exact smul_ne_zero hd coverGenerator_ne_zero

/-- The unit intersection case needs no boundary correction. -/
theorem pullback_ne_zero_of_point (h : g ⁻¹' A ⊆ {p}) (z : Supported _ A 2)
    (he : SingularSupportsPullback.pullback g h 2 z =
      ProjectiveLineSupportedPoint.supportedGysin p (ProjectiveLineSupportedPoint.pointUnit p)) :
    cohomologyPullback g 2 (forget _ A 2 z) ≠ 0 := by
  have hn := LinearMap.congr_fun (SingularSupportsPullback.pullback_forget g h 2) z
  rw [LinearMap.comp_apply, LinearMap.comp_apply, he] at hn
  exact (hn.symm.trans (ProjectiveLineSupportedPoint.gysin_pointUnit p)) ▸
    coverGenerator_ne_zero

end HodgeConjecture.ToricLineTest
