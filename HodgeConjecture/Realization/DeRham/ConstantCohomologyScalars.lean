module

public import HodgeConjecture.SheafCohomology.DerivedScalarRestriction

/-!
# Scalars on cohomology with constant coefficients

Multiplication on sections commutes with every sheaf morphism and lifts
to termwise multiplication on any injective resolution.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory TopologicalSpace HomologicalComplex

namespace HodgeConjecture.SheafCohomology.ScalarRestriction

variable {R : Type} [CommRing R] {X : TopCat.{0}}

private def onSections (c : R) (F : TopCat.Sheaf (ModuleCat.{0} R) X) : F ⟶ F :=
  ObjectProperty.homMk {
    app := fun _ ↦ c • 𝟙 _
    naturality := by
      intro U V f
      rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id] }

private theorem onSections_comm (c : R) {F G : TopCat.Sheaf (ModuleCat.{0} R) X} (f : F ⟶ G) :
    f ≫ onSections c G = onSections c F ≫ f := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  change f.hom.app U ≫ (c • 𝟙 _) = (c • 𝟙 _) ≫ f.hom.app U
  rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]

private theorem constant_map_smul (X : TopCat.{0}) (c : R) :
    (CategoryTheory.constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} R)).map
      (c • 𝟙 (ModuleCat.of R R)) = onSections c (ConstantLift.sheaf R X) := by
  apply ObjectProperty.hom_ext
  apply sheafify_hom_ext _ _ _ (ConstantLift.sheaf R X).property
  change toSheafify _ _ ≫ sheafifyMap _ ((Functor.const (Opens X)ᵒᵖ).map
    (c • 𝟙 (ModuleCat.of R R))) = _
  rw [← toSheafify_naturality]
  apply NatTrans.ext
  funext U
  change (c • 𝟙 _) ≫ (toSheafify (Opens.grothendieckTopology X) (ConstantLift.presheaf R X)).app U =
    (toSheafify (Opens.grothendieckTopology X) (ConstantLift.presheaf R X)).app U ≫ (c • 𝟙 _)
  rw [Linear.comp_smul, Linear.smul_comp]
  rfl

private theorem homology_smul {K : CochainComplex (ModuleCat.{0} R) ℕ}
    (φ : K ⟶ K) (n : ℕ) (c : R) (h : φ.f n = c • 𝟙 _) :
    homologyMap φ n = c • 𝟙 _ := by
  have hcycles : cyclesMap φ n = c • 𝟙 _ := by
    rw [← cancel_mono (K.iCycles n), cyclesMap_i, h, Linear.comp_smul,
      Linear.smul_comp, Category.comp_id, Category.id_comp]
  rw [← cancel_epi (K.homologyπ n), homologyπ_naturality, hcycles,
    Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]

/-- Applying derived sections to scalar multiplication on a constant coefficient module. -/
theorem constantCohomology_map_smul_id (X : TopCat.{0}) (n : ℕ) (c : R) :
    ((SheafHypercohomology.globalSections R X).rightDerived n).map
      ((CategoryTheory.constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} R)).map
        (c • 𝟙 (ModuleCat.of R R))) = c • 𝟙 _ := by
  rw [constant_map_smul]
  let F := ConstantLift.sheaf R X
  let I := injectiveResolution F
  let G := SheafHypercohomology.globalSections R X
  let φ : I.cocomplex ⟶ I.cocomplex :=
    { f := fun i ↦ onSections c (I.cocomplex.X i)
      comm' := fun i j _ ↦ (onSections_comm c (I.cocomplex.d i j)).symm }
  apply (cancel_mono (I.isoRightDerivedObj G n).hom).mp
  refine (InjectiveResolution.isoRightDerivedObj_hom_naturality (onSections c F) I I φ
    (onSections_comm c (I.ι.f 0)) G n).trans ?_
  have h : homologyMap ((G.mapHomologicalComplex (.up ℕ)).map φ) n = c • 𝟙 _ :=
    homology_smul _ n c rfl
  change (I.isoRightDerivedObj G n).hom ≫
    homologyMap ((G.mapHomologicalComplex (.up ℕ)).map φ) n =
    (c • 𝟙 _) ≫ (I.isoRightDerivedObj G n).hom
  rw [h, Linear.comp_smul, Linear.smul_comp]
  rfl

end HodgeConjecture.SheafCohomology.ScalarRestriction
