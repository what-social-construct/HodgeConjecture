module

public import HodgeConjecture.Realization.Etale.AffineLifts
public import HodgeConjecture.Realization.Etale.AffineUnitCocycle
public import HodgeConjecture.Realization.Etale.FirstCohomology
public import HodgeConjecture.Realization.Etale.LineClutch
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Vanishing of H¹ of the étale sheaf of units over a unique factorization domain

Refine the local lifting problem for H¹ to one surjective étale affine cover.
Such a cover is faithfully flat, so unit cocycles over a UFD are coboundaries.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleLine

open AlgebraicGeometry CategoryTheory EtaleCohomology EtaleTate

/-- First étale cohomology with coefficients in units vanishes over a UFD. -/
theorem affine_ufd (R : CommRingCat.{0}) [IsDomain R] [UniqueFactorizationMonoid R] :
    Subsingleton (H bigUnits 1 (Spec R)) := by
  apply first_subsingleton_of_lifts
  intro G F g _ x
  obtain ⟨S, f, hs, he, y, hy⟩ := affine_lift g x
  refine ⟨Spec S, Spec.map f, ?_, ?_, y, hy⟩
  · rw [← Scheme.Hom.presieve₀_cover.{0, 0} (P := @Etale) (Spec.map f) he]
    exact Scheme.Cover.mem_grothendieckTopology _
  · let : Algebra R S := f.hom.toAlgebra
    have : Module.FaithfullyFlat R S :=
      (flat_and_surjective_SpecMap_iff f).mp ⟨inferInstance, hs⟩
    exact cechOneTrivial_of_ufd R S

/-- Vanishing on the affine line over a UFD. -/
theorem affine_polynomial (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] :
    Subsingleton (H bigUnits 1 (Spec (.of (Polynomial R)))) :=
  affine_ufd (.of (Polynomial R))

/-- Vanishing on the product of the punctured complex line with the affine line. -/
theorem affine_cylinder :
    Subsingleton (H bigUnits 1 (Spec (.of (Polynomial (LaurentPolynomial ℂ))))) := by
  have : IsDomain (LaurentPolynomial ℂ) :=
    IsLocalization.Away.isDomain _ (Polynomial.X_ne_zero (R := ℂ))
  have : UniqueFactorizationMonoid (LaurentPolynomial ℂ) :=
    UniqueFactorizationMonoid.of_isLocalization
      (Submonoid.powers (Polynomial.X : Polynomial ℂ)) (LaurentPolynomial ℂ)
  exact affine_polynomial (LaurentPolynomial ℂ)

end HodgeConjecture.EtaleLine
