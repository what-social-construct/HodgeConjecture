module

public import HodgeConjecture.Realization.Etale.SmallRoots
public import Mathlib.CategoryTheory.Sites.ConstantSheaf

/-!
# Sections of a sheafified map from a constant presheaf

After restricting to the small étale site, evaluation of the adjoint at the
identity chart agrees with the original map followed by big-site sheafification.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleCohomology

open AlgebraicGeometry CategoryTheory Opposite EtaleTate

attribute [local instance] continuous cocontinuous

/-- The sections adjunction evaluates a sheafified constant-source map at the identity chart. -/
theorem sheafifySections (X : Scheme.{0}) (M : Ab.{1}) (P : Scheme.{0}ᵒᵖ ⥤ Ab.{1})
    (g : (Functor.const X.Etaleᵒᵖ).obj M ⟶ (Scheme.Etale.forget X ⋙ Over.forget X).op ⋙ P) :
    (constantSheafAdj X.smallEtaleTopology Ab.{1}
      (MorphismProperty.Over.mkIdTerminal (@Etale) X)).homEquiv M
      ((restrictSmall X).obj ((presheafToSheaf Scheme.etaleTopology Ab.{1}).obj P))
      ((presheafToSheaf X.smallEtaleTopology Ab.{1}).map g ≫
        ((restrictSheafifyIso X).app P).inv) =
      g.app (op (MorphismProperty.Over.mk ⊤ (𝟙 X) (inferInstance : Etale (𝟙 X)))) ≫
        (toSheafify Scheme.etaleTopology P).app (op X) := by
  have := Functor.isContinuous_comp (Scheme.Etale.forget X) (Over.forget X)
    X.smallEtaleTopology (Scheme.etaleTopology.over X) Scheme.etaleTopology
  have := isCocontinuous_comp (Scheme.Etale.forget X) (Over.forget X)
    X.smallEtaleTopology (Scheme.etaleTopology.over X) (L := Scheme.etaleTopology)
  have h : toSheafify X.smallEtaleTopology ((Scheme.Etale.forget X ⋙ Over.forget X).op ⋙ P) ≫
      ((restrictSheafifyIso X).app P).inv.hom =
      Functor.whiskerLeft (Scheme.Etale.forget X ⋙ Over.forget X).op
        (toSheafify Scheme.etaleTopology P) :=
    (Scheme.Etale.forget X ⋙ Over.forget X).toSheafify_pullbackSheafificationCompatibility
      Ab.{1} X.smallEtaleTopology Scheme.etaleTopology P
  let U : X.Etale := MorphismProperty.Over.mk ⊤ (𝟙 X) (inferInstance : Etale (𝟙 X))
  change 𝟙 M ≫ (toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj M) ≫
    sheafifyMap X.smallEtaleTopology g ≫ ((restrictSheafifyIso X).app P).inv.hom).app (op U) = _
  rw [Category.id_comp, ← toSheafify_naturality_assoc, h]
  rfl

end HodgeConjecture.EtaleCohomology

end
