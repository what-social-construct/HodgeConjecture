module

public import HodgeConjecture.Realization.Etale.SmallRoots

/-!
# Units on the two étale sites

The coefficient functor uses additive notation on units, so multiplication
by m is the m-th power. Both sites use the same presheaf of global units.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleTate

open AlgebraicGeometry CategoryTheory Opposite EtaleCohomology

/-- The multiplicative group in additive notation. -/
def unitsFunctor : CommRingCat.{0} ⥤ Ab.{0} where
  obj R := AddCommGrpCat.of (Additive Rˣ)
  map f := AddCommGrpCat.ofHom (Units.map f.hom.toMonoidHom).toAdditive
  map_id _ := by rfl
  map_comp _ _ := by rfl

/-- Units in the ring of global sections, in the coefficient universe. -/
def unitsPresheaf : Scheme.{0}ᵒᵖ ⥤ Ab.{1} :=
  Scheme.Γ ⋙ unitsFunctor ⋙ AddCommGrpCat.uliftFunctor.{1}

def bigUnits : SiteSheaf := (presheafToSheaf Scheme.etaleTopology Ab.{1}).obj unitsPresheaf

def smallUnits (X : Scheme.{0}) : smallSheaf X := (smallSheafify X).obj unitsPresheaf

def restrictUnitsIso (X : Scheme.{0}) :
    (restrictSmall X).obj bigUnits ≅ smallUnits X :=
  (restrictSheafifyIso X).app unitsPresheaf

end HodgeConjecture.EtaleTate
