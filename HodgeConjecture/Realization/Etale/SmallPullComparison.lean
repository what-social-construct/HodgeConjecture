module

public import HodgeConjecture.Realization.Etale.EtaleInverseImage
public import HodgeConjecture.Realization.Etale.BigSmall

/-!
# Comparing restriction to small étale sites with inverse image

For an abelian sheaf on the absolute big site, restriction of sections along
the first projection of a fiber product gives a morphism into the direct
image. Its adjoint compares the two sheaves over the new base.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleCohomology

open AlgebraicGeometry CategoryTheory Opposite

variable {X Y : Scheme.{0}} (f : X ⟶ Y)

/-- On an étale object U over Y, restrict sections from U to U ×[Y] X. -/
def pullSections (F : SiteSheaf) : (restrictSmall Y).obj F ⟶
    ((changeSite f).sheafPushforwardContinuous Ab.{1}
      Y.smallEtaleTopology X.smallEtaleTopology).obj ((restrictSmall X).obj F) where
  hom := Functor.whiskerRight (NatTrans.op (changeProjection f)) F.obj

theorem pullSections_app (F : SiteSheaf) (U : Y.Etaleᵒᵖ) :
    (pullSections f F).hom.app U = F.obj.map ((changeProjection f).app U.unop).op := rfl

theorem pullSections_naturality {F G : SiteSheaf} (g : F ⟶ G) :
    (restrictSmall Y).map g ≫ pullSections f G =
      pullSections f F ≫ ((changeSite f).sheafPushforwardContinuous Ab.{1}
        Y.smallEtaleTopology X.smallEtaleTopology).map ((restrictSmall X).map g) := by
  apply (sheafToPresheaf Y.smallEtaleTopology Ab.{1}).map_injective
  apply NatTrans.ext
  funext U
  exact (g.hom.naturality ((changeProjection f).app U.unop).op).symm

/-- Inverse image of the restriction maps naturally to restriction on the new base. -/
def restrictionPull : restrictSmall Y ⋙ inverseImage f ⟶ restrictSmall X where
  app F := ((inverseImageAdj f).homEquiv _ _).symm (pullSections f F)
  naturality _ _ g := (inverseImageAdj f).homEquiv_naturality_right_square
    _ _ _ _ (pullSections_naturality f g)

theorem restrictionPull_adj (F : SiteSheaf) :
    (inverseImageAdj f).homEquiv _ _ ((restrictionPull f).app F) = pullSections f F :=
  Equiv.apply_symm_apply _ _

end HodgeConjecture.EtaleCohomology

end
