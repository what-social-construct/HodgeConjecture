module

public import HodgeConjecture.Realization.Etale.AffineUnitUFD

/-!
# Vanishing of H¹ of the étale sheaf of units over a principal ideal domain

Specialize the UFD theorem to the two affine charts used to clutch the coordinate.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleLine

open AlgebraicGeometry CategoryTheory EtaleCohomology EtaleTate

/-- First étale cohomology with coefficients in units vanishes over a PID. -/
theorem affine_pid (R : CommRingCat.{0}) [IsDomain R] [IsPrincipalIdealRing R] :
    Subsingleton (H bigUnits 1 (Spec R)) :=
  affine_ufd R

/-- In particular the two copies of the affine line used to clutch the coordinate
have vanishing H¹ of units. -/
theorem chart_subsingleton : Subsingleton (H bigUnits 1 Chart) :=
  affine_pid (.of (Polynomial ℂ))

end HodgeConjecture.EtaleLine
