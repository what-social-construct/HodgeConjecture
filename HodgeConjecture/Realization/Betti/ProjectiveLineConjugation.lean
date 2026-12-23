module

public import HodgeConjecture.Realization.Betti.Examples.ProjectiveLineReciprocal

@[expose] public section

/-!
# Complex conjugation on the projective line

Conjugation preserves the two charts in order and acts by inversion on
the unit circle in their overlap. Mayer–Vietoris naturality transfers the
sign of inversion on H¹ to the pullback on H² of the projective line.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.ProjectiveLineConjugation

open CategoryTheory ProjectiveLineComplexPoints ProjectiveLineAnalyticCover
open ProjectiveLineReciprocal (Overlap circleInclusion circleInclusion_coe
  circleInclusion_pullback_injective)
open scoped ComplexConjugate

/-- Extend conjugation on the affine chart by fixing the point at infinity. -/
def conjHomeomorph : Point ≃ₜ Point :=
  onePointHomeomorph.trans
    (Complex.conjCLE.toHomeomorph.onePointCongr.trans onePointHomeomorph.symm)

def pointMap : TopCat.of Point ⟶ TopCat.of Point :=
  TopCat.ofHom ⟨conjHomeomorph, conjHomeomorph.continuous⟩

@[simp]
theorem pointMap_finite (z : ℂ) : pointMap (finite z) = finite (conj z) := by
  change conjHomeomorph (finite z) = _
  simp [conjHomeomorph, Homeomorph.onePointCongr]

@[simp]
theorem pointMap_infinity : pointMap infinity = infinity := by
  change conjHomeomorph infinity = _
  simp [conjHomeomorph, Homeomorph.onePointCongr]

@[simp]
theorem pointMap_reciprocal (z : ℂ) : pointMap (reciprocal z) = reciprocal (conj z) := by
  by_cases hz : z = 0
  · rw [hz, map_zero]
    exact pointMap_infinity
  rw [reciprocal_eq_finite_inv z hz, pointMap_finite, map_inv₀,
    reciprocal_eq_finite_inv _ (by simpa using hz)]

theorem pointMap_involutive : Function.Involutive pointMap := by
  intro p
  rcases finite_or_infinity p with ⟨z, rfl⟩ | rfl
  · rw [pointMap_finite, pointMap_finite, starRingEnd_self_apply]
  · rw [pointMap_infinity, pointMap_infinity]

theorem mapsTo_finiteOpen : Set.MapsTo pointMap finiteOpen finiteOpen := by
  rintro _ ⟨z, rfl⟩
  exact ⟨conj z, (pointMap_finite z).symm⟩

theorem mapsTo_reciprocalOpen : Set.MapsTo pointMap reciprocalOpen reciprocalOpen := by
  rintro _ ⟨z, rfl⟩
  exact ⟨conj z, (pointMap_reciprocal z).symm⟩

def overlapMap : TopCat.of Overlap ⟶ TopCat.of Overlap :=
  SingularMayerVietorisNaturality.intersectionMap pointMap
    finiteOpen reciprocalOpen finiteOpen reciprocalOpen mapsTo_finiteOpen mapsTo_reciprocalOpen

theorem circleInclusion_conj :
    circleInclusion ≫ overlapMap = CircleInversion.inversionMap ≫ circleInclusion := by
  ext z : 1
  apply Subtype.ext
  change pointMap (circleInclusion z : Point) = (circleInclusion z⁻¹ : Point)
  rw [circleInclusion_coe, pointMap_finite, circleInclusion_coe, Circle.coe_inv_eq_conj]

theorem overlap_cohomologyPullback_conj (z : SingularCochains.Cohomology (TopCat.of Overlap) 1) :
    SingularCochains.cohomologyPullback overlapMap 1 z = -z := by
  apply circleInclusion_pullback_injective
  simpa only [SingularCochains.cohomologyPullback_comp, ModuleCat.comp_apply,
    CircleInversion.cohomologyPullback_inversion, map_neg] using
    congrArg (fun f ↦ SingularCochains.cohomologyPullback f 1 z) circleInclusion_conj

/-- Conjugation reverses the orientation of the projective line. -/
theorem cohomologyPullback_conj (z : SingularCochains.Cohomology (TopCat.of Point) 2) :
    SingularCochains.cohomologyPullback pointMap 2 z = -z := by
  obtain ⟨w, rfl⟩ := ProjectiveLineSingularCohomology.connectingIso.toLinearEquiv.surjective z
  have h := SingularMayerVietorisNaturality.connecting_naturality pointMap
    finiteOpen reciprocalOpen finiteOpen reciprocalOpen mapsTo_finiteOpen mapsTo_reciprocalOpen
    isOpen_finiteOpen isOpen_reciprocalOpen cover isOpen_finiteOpen isOpen_reciprocalOpen cover 1
  have hw := congrArg (fun f ↦ f w) h
  change SingularCochains.cohomologyPullback pointMap 2
      (ProjectiveLineSingularCohomology.connecting w) =
    ProjectiveLineSingularCohomology.connecting
      (SingularCochains.cohomologyPullback overlapMap 1 w) at hw
  rw [overlap_cohomologyPullback_conj, map_neg] at hw
  exact hw

end HodgeConjecture.ProjectiveLineConjugation

end
