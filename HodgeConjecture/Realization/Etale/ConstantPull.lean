module

public import HodgeConjecture.Realization.Etale.EtaleInverseImage
public import Mathlib.CategoryTheory.Sites.ConstantSheaf

/-!
# Constant sheaves under étale inverse image

The terminal chart over Y pulls back to a terminal chart over X. Evaluating
the inverse image adjunction there identifies the two constant sheaves.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleCohomology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

abbrev terminalChart (X : Scheme.{0}) : X.Etale :=
  MorphismProperty.Over.mk ⊤ (𝟙 X) (inferInstance : Etale _)

abbrev constAb (X : Scheme.{0}) (M : Ab.{1}) : smallSheaf X :=
  (constantSheaf X.smallEtaleTopology Ab.{1}).obj M

def constantSections (X : Scheme.{0}) (M : Ab.{1}) (F : smallSheaf X) :
    (constAb X M ⟶ F) ≃ (M ⟶ F.obj.obj (op (terminalChart X))) :=
  (constantSheafAdj X.smallEtaleTopology Ab.{1}
    (MorphismProperty.Over.mkIdTerminal (@Etale) X)).homEquiv M F

theorem constantSections_comp {X : Scheme.{0}} {M : Ab.{1}} {F G : smallSheaf X}
    (a : constAb X M ⟶ F) (b : F ⟶ G) :
    constantSections X M G (a ≫ b) = constantSections X M F a ≫ b.hom.app _ :=
  (constantSheafAdj X.smallEtaleTopology Ab.{1}
    (MorphismProperty.Over.mkIdTerminal (@Etale) X)).homEquiv_naturality_right a b

variable {X Y : Scheme.{0}} (f : X ⟶ Y)

def terminalChange : terminalChart X ≅ (changeSite f).obj (terminalChart Y) :=
  (MorphismProperty.Over.mkIdTerminal (@Etale) X).uniqueUpToIso
    (IsTerminal.isTerminalObj (changeSite f) _ (MorphismProperty.Over.mkIdTerminal (@Etale) Y))

theorem terminalChange_projection :
    (terminalChange f).hom.left ≫ (changeProjection f).app (terminalChart Y) = f := by
  have h : (terminalChange f).hom.left ≫ pullback.snd (𝟙 Y) f = 𝟙 X :=
    (terminalChange f).hom.w
  change _ ≫ pullback.fst (𝟙 Y) f = _
  have e := pullback.condition (f := 𝟙 Y) (g := f)
  rw [Category.comp_id] at e
  rw [e, ← Category.assoc, h]
  exact Category.id_comp f

variable (M : Ab.{1})

abbrev changePush :=
  (changeSite f).sheafPushforwardContinuous Ab.{1} Y.smallEtaleTopology X.smallEtaleTopology

def constantPullEquiv (F : smallSheaf X) :
    ((inverseImage f).obj (constAb Y M) ⟶ F) ≃ (constAb X M ⟶ F) :=
  ((inverseImageAdj f).homEquiv _ F).trans ((constantSections Y M ((changePush f).obj F)).trans
    ((F.obj.mapIso (terminalChange f).op).homToEquiv.trans (constantSections X M F).symm))

theorem constantPullEquiv_apply (F : smallSheaf X) (a : (inverseImage f).obj (constAb Y M) ⟶ F) :
    constantSections X M F (constantPullEquiv f M F a) =
      constantSections Y M ((changePush f).obj F) ((inverseImageAdj f).homEquiv _ F a) ≫
        F.obj.map (terminalChange f).hom.op := by
  simp only [constantPullEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

theorem constantPullEquiv_comp (F : smallSheaf X) (a : (inverseImage f).obj (constAb Y M) ⟶ F) :
    constantPullEquiv f M _ (𝟙 _) ≫ a = constantPullEquiv f M F a := by
  apply (constantSections X M F).injective
  rw [constantSections_comp, constantPullEquiv_apply, constantPullEquiv_apply, Category.assoc, a.hom.naturality]
  have e := (inverseImageAdj f).homEquiv_naturality_right (𝟙 _) a
  rw [Category.id_comp] at e
  rw [e, constantSections_comp, Category.assoc]
  rfl

def constantPull : constAb X M ≅ (inverseImage f).obj (constAb Y M) := by
  have : IsIso (constantPullEquiv f M _ (𝟙 _)) := by
    apply isIso_of_coyoneda_map_bijective
    intro F
    simp_rw [constantPullEquiv_comp]
    exact (constantPullEquiv f M F).bijective
  exact asIso (constantPullEquiv f M _ (𝟙 _))

theorem constantPull_comp (F : smallSheaf X) (a : (inverseImage f).obj (constAb Y M) ⟶ F) :
    constantSections X M F ((constantPull f M).hom ≫ a) =
      constantSections Y M ((changePush f).obj F) ((inverseImageAdj f).homEquiv _ F a) ≫
        F.obj.map (terminalChange f).hom.op := by
  change constantSections X M F (constantPullEquiv f M _ (𝟙 _) ≫ a) = _
  rw [constantPullEquiv_comp, constantPullEquiv_apply]

end HodgeConjecture.EtaleCohomology
