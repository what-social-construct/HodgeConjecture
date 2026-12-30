/-
The pointwise Kan extension argument adapts Mathlib/CategoryTheory/Functor/Flat.lean.
Copyright (c) 2021 Andrew Yang. All rights reserved.
Released under the Apache License, Version 2.0.
-/
module

public import HodgeConjecture.Realization.Etale.BigCohomology
public import Mathlib.CategoryTheory.Sites.Pullback

/-!
# Restricting abelian sheaves to the small étale site

Restriction factors through the étale topology on the slice over X.
The small site inclusion into this slice preserves finite limits.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleCohomology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

variable (X : Scheme.{0})

abbrev overSheaf := Sheaf (Scheme.etaleTopology.over X) Ab.{1}

abbrev smallSheaf := Sheaf X.smallEtaleTopology Ab.{1}

local instance flat : RepresentablyFlat (Scheme.Etale.forget X) :=
  flat_of_preservesFiniteLimits _

local instance continuous :
    (Scheme.Etale.forget X).IsContinuous X.smallEtaleTopology (Scheme.etaleTopology.over X) := by
  rw [Functor.isContinuous_iff_coverPreserving]
  exact Functor.coverPreserving_restrictedTopology
    (MorphismProperty.Over.forget (@Etale) ⊤ X) (X.overGrothendieckTopology (@Etale))

local instance cocontinuous :
    (Scheme.Etale.forget X).IsCocontinuous X.smallEtaleTopology (Scheme.etaleTopology.over X) :=
  inferInstanceAs ((MorphismProperty.Over.forget (@Etale) ⊤ X).IsCocontinuous
    (X.smallGrothendieckTopology (@Etale)) (X.overGrothendieckTopology (@Etale)))

/-- Restriction from the absolute big étale site to the big site over X. -/
def restrictOver : SiteSheaf ⥤ overSheaf X :=
  (Over.forget X).sheafPushforwardContinuous Ab.{1} (Scheme.etaleTopology.over X)
    Scheme.etaleTopology

/-- Restriction from schemes over X to étale schemes over X. -/
def overToSmall : overSheaf X ⥤ smallSheaf X :=
  (Scheme.Etale.forget X).sheafPushforwardContinuous Ab.{1} X.smallEtaleTopology
    (Scheme.etaleTopology.over X)

def restrictSmall : SiteSheaf ⥤ smallSheaf X := restrictOver X ⋙ overToSmall X

/-- Left adjoint to restriction along the small étale inclusion. -/
def extendSmall : smallSheaf X ⥤ overSheaf X :=
  (Scheme.Etale.forget X).sheafPullback Ab.{1} X.smallEtaleTopology
    (Scheme.etaleTopology.over X)

def extendSmallAdj : extendSmall X ⊣ overToSmall X :=
  (Scheme.Etale.forget X).sheafAdjunctionContinuous Ab.{1} X.smallEtaleTopology
    (Scheme.etaleTopology.over X)

instance restrictOver_preservesFiniteLimits : PreservesFiniteLimits (restrictOver X) := by
  unfold restrictOver
  infer_instance

instance restrictOver_preservesFiniteColimits : PreservesFiniteColimits (restrictOver X) := by
  have : (restrictOver X).IsLeftAdjoint :=
    ((Over.forget X).sheafAdjunctionCocontinuous Ab.{1} (Scheme.etaleTopology.over X)
      Scheme.etaleTopology).isLeftAdjoint
  infer_instance

instance overToSmall_preservesFiniteLimits : PreservesFiniteLimits (overToSmall X) := by
  have := (extendSmallAdj X).isRightAdjoint
  infer_instance

instance overToSmall_preservesFiniteColimits : PreservesFiniteColimits (overToSmall X) := by
  have : (overToSmall X).IsLeftAdjoint :=
    ((Scheme.Etale.forget X).sheafAdjunctionCocontinuous Ab.{1} X.smallEtaleTopology
      (Scheme.etaleTopology.over X)).isLeftAdjoint
  infer_instance

instance restrictSmall_preservesFiniteLimits : PreservesFiniteLimits (restrictSmall X) :=
  comp_preservesFiniteLimits _ _

instance restrictSmall_preservesFiniteColimits : PreservesFiniteColimits (restrictSmall X) :=
  comp_preservesFiniteColimits _ _

instance extendSmall_preservesFiniteColimits : PreservesFiniteColimits (extendSmall X) := by
  have := (extendSmallAdj X).isLeftAdjoint
  infer_instance

section

-- Mathlib's `lanEvaluationIsoColim` and `lan_preservesFiniteLimits_of_flat`
-- are stated for small categories. Here the site has objects in Type 1
-- and homs in Type. Use the same pointwise formula with AB5 in Ab.{1}.
variable {C D : Type 1} [Category.{0} C] [Category.{0} D]

set_option backward.defeqAttrib.useBackward true in
private def lanAbEvaluationIso (F : C ⥤ D) (Y : D) :
    F.lan ⋙ (evaluation D Ab.{1}).obj Y ≅
      (Functor.whiskeringLeft _ _ Ab.{1}).obj (CostructuredArrow.proj F Y) ⋙ colim :=
  NatIso.ofComponents (fun G =>
    IsColimit.coconePointUniqueUpToIso
      (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G Y)
      (colimit.isColimit _)) (fun {G₁ G₂} φ => by
        apply (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G₁ Y).hom_ext
        intro T
        have h₁ := fun (G : C ⥤ Ab.{1}) => IsColimit.comp_coconePointUniqueUpToIso_hom
          (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G Y) (colimit.isColimit _) T
        have h₂ := congr_app (F.lanUnit.naturality φ) T.left
        dsimp at h₁ h₂ ⊢
        simp only [Category.assoc] at h₁ ⊢
        simp only [Functor.lan, Functor.lanUnit] at h₂ ⊢
        rw [reassoc_of% h₁, NatTrans.naturality_assoc, ← reassoc_of% h₂, h₁,
          ι_colimMap, Functor.whiskerLeft_app]
        rfl)

private theorem lanAb_preservesFiniteLimits (F : C ⥤ D) [RepresentablyFlat F] :
    PreservesFiniteLimits (F.op.lan : _ ⥤ Dᵒᵖ ⥤ Ab.{1}) := by
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0}
  intro J _ _
  apply preservesLimitsOfShape_of_evaluation _ J
  intro Y
  have : IsFiltered (CostructuredArrow F.op Y) :=
    IsFiltered.of_equivalence (structuredArrowOpEquivalence F (unop Y))
  exact preservesLimitsOfShape_of_natIso (lanAbEvaluationIso F.op Y).symm

end

instance extendSmall_preservesFiniteLimits : PreservesFiniteLimits (extendSmall X) := by
  have := lanAb_preservesFiniteLimits (Scheme.Etale.forget X)
  unfold extendSmall
  apply Functor.sheafPullbackConstruction.preservesFiniteLimits

end HodgeConjecture.EtaleCohomology
