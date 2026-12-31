module

public import HodgeConjecture.Realization.Etale.SmallSite
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Inverse image on small étale sites

The base change of an étale object is its fiber product with the new base.
For exactness we compare inverse image with extension to the big slice,
restriction along composition in the slice, and restriction back to the
small site. The comparison follows by identifying the right adjoints.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleCohomology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {X Y : Scheme.{0}} (f : X ⟶ Y)

/-- Base change on the small étale sites. -/
def changeSite : Y.Etale ⥤ X.Etale :=
  MorphismProperty.Over.pullback (@Etale : MorphismProperty Scheme.{0}) ⊤ f

instance changeSite_preservesFiniteLimits : PreservesFiniteLimits (changeSite f) := by
  have : PreservesFiniteLimits (changeSite f ⋙ Scheme.Etale.forget X) :=
    inferInstanceAs (PreservesFiniteLimits (Scheme.Etale.forget Y ⋙ Over.pullback f))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (Scheme.Etale.forget X)

instance changeSite_flat : RepresentablyFlat (changeSite f) :=
  flat_of_preservesFiniteLimits _

/-- The first projection from the base change of an étale object. -/
def changeProjection :
    changeSite f ⋙ Scheme.Etale.forget X ⋙ Over.forget X ⟶
      Scheme.Etale.forget Y ⋙ Over.forget Y where
  app U := pullback.fst U.hom f
  naturality U V g := by
    change ((changeSite f).map g).left ≫ pullback.fst V.hom f = pullback.fst U.hom f ≫ g.left
    simp [changeSite]

attribute [local instance] continuous cocontinuous

instance changeSite_continuous :
    (changeSite f).IsContinuous Y.smallEtaleTopology X.smallEtaleTopology := by
  rw [Functor.isContinuous_iff_coverPreserving]
  apply CoverPreserving.of_comp_of_isCocontinuous _ _ (Scheme.Etale.forget X)
    (L := Scheme.etaleTopology.over X)
  change CoverPreserving _ _ (Scheme.Etale.forget Y ⋙ Over.pullback f)
  exact CoverPreserving.comp Y.smallEtaleTopology (Scheme.etaleTopology.over Y)
    (CoverPreserving.of_isContinuous (Scheme.Etale.forget Y) _ _)
    (CoverPreserving.of_isContinuous (Over.pullback f) _ _)

/-- Pullback of abelian sheaves on the small étale sites. -/
def inverseImage : smallSheaf Y ⥤ smallSheaf X :=
  (changeSite f).sheafPullback Ab.{1} Y.smallEtaleTopology X.smallEtaleTopology

/-- The sheaf inverse image is left adjoint to precomposition by base change. -/
def inverseImageAdj : inverseImage f ⊣
    (changeSite f).sheafPushforwardContinuous Ab.{1} Y.smallEtaleTopology X.smallEtaleTopology :=
  (changeSite f).sheafAdjunctionContinuous Ab.{1} Y.smallEtaleTopology X.smallEtaleTopology

instance inverseImage_preservesFiniteColimits : PreservesFiniteColimits (inverseImage f) := by
  have := (inverseImageAdj f).isLeftAdjoint
  infer_instance

instance inverseImage_additive : (inverseImage f).Additive := by
  have : PreservesBinaryBiproducts (inverseImage f) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

private def rightExtension (X : Scheme.{0}) : smallSheaf X ⥤ overSheaf X :=
  (Scheme.Etale.forget X).sheafPushforwardCocontinuous Ab.{1}
    X.smallEtaleTopology (Scheme.etaleTopology.over X)

private def rightExtensionAdj (X : Scheme.{0}) : overToSmall X ⊣ rightExtension X :=
  (Scheme.Etale.forget X).sheafAdjunctionCocontinuous Ab.{1}
    X.smallEtaleTopology (Scheme.etaleTopology.over X)

/-- Restricting a right Kan extension along a fully faithful inclusion recovers the sheaf. -/
private def rightExtensionRestrict (X : Scheme.{0}) :
    rightExtension X ⋙ overToSmall X ≅ 𝟭 (smallSheaf X) := by
  have hi (F : smallSheaf X) : IsIso ((rightExtensionAdj X).counit.app F) := by
    have : IsIso (((sheafToPresheaf X.smallEtaleTopology Ab.{1}).map
        ((rightExtensionAdj X).counit.app F))) := by
      change IsIso (((rightExtensionAdj X).counit.app F).hom)
      unfold rightExtensionAdj
      rw [Functor.sheafAdjunctionCocontinuous_counit_app_hom]
      infer_instance
    exact isIso_of_reflects_iso _ (sheafToPresheaf X.smallEtaleTopology Ab.{1})
  have : IsIso (rightExtensionAdj X).counit := NatIso.isIso_of_isIso_app _
  exact asIso (rightExtensionAdj X).counit

private def overInverseImage : overSheaf Y ⥤ overSheaf X :=
  (Over.map f).sheafPushforwardContinuous Ab.{1} (Scheme.etaleTopology.over X)
    (Scheme.etaleTopology.over Y)

private def inverseImageIso :
    inverseImage f ≅ extendSmall Y ⋙ overInverseImage f ⋙ overToSmall X := by
  let a := (Over.mapPullbackAdj f).sheafPushforwardContinuous (E := Ab.{1})
    (Scheme.etaleTopology.over X) (Scheme.etaleTopology.over Y)
  let b := (extendSmallAdj Y).comp (a.comp (rightExtensionAdj X))
  let p := (changeSite f).sheafPushforwardContinuous Ab.{1}
    Y.smallEtaleTopology X.smallEtaleTopology
  exact (inverseImageAdj f).leftAdjointUniq
    (b.ofNatIsoRight (Functor.isoWhiskerRight (rightExtensionRestrict X) p ≪≫ p.leftUnitor))

instance inverseImage_preservesFiniteLimits : PreservesFiniteLimits (inverseImage f) := by
  have : PreservesFiniteLimits (overInverseImage f) := by
    unfold overInverseImage
    infer_instance
  exact preservesFiniteLimits_of_natIso (inverseImageIso f).symm

end HodgeConjecture.EtaleCohomology

end
