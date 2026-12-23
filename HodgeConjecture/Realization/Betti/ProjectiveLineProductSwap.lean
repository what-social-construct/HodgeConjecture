module

public import HodgeConjecture.Realization.Betti.ProjectiveLineProductConjugateGraph

/-!
# Exchanging the factors of the product of two projective lines

The symmetry of the scheme fiber product acts on absolute singular H² and
on relative H² supported on the union of the two zero fibers. Its pullbacks
exchange the projection classes and their extended Thom lifts.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace HodgeConjecture.ProjectiveLineProductGraph

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ProjectiveLineProductBetti ProjectiveLineProductRulingSupport
open ProjectiveLineProductFiberSupportedClass (firstMap secondMap)
open SingularCochains

/-- The symmetry of the actual scheme fiber product over Spec ℂ. -/
def swapScheme : projectiveLineProduct ℂ ≅ projectiveLineProduct ℂ :=
  pullbackSymmetry lineStructure lineStructure

@[simp] theorem swapScheme_fst :
    swapScheme.hom ≫ projectiveLineProductFst ℂ = projectiveLineProductSnd ℂ :=
  pullbackSymmetry_hom_comp_fst _ _

@[simp] theorem swapScheme_snd :
    swapScheme.hom ≫ projectiveLineProductSnd ℂ = projectiveLineProductFst ℂ :=
  pullbackSymmetry_hom_comp_snd _ _

theorem swapScheme_over :
    swapScheme.hom ≫ projectiveLineProductStructureMorphism ℂ =
      projectiveLineProductStructureMorphism ℂ := by
  rw [projectiveLineProductStructureMorphism, ← Category.assoc, swapScheme_fst]
  exact projectiveLineProductSnd_comp_structureMorphism ℂ

theorem swapScheme_comp : swapScheme.hom ≫ swapScheme.hom = 𝟙 _ := by
  apply projectiveLineProduct_hom_ext ℂ
  · rw [Category.assoc, swapScheme_fst, swapScheme_snd, Category.id_comp]
  · rw [Category.assoc, swapScheme_snd, swapScheme_fst, Category.id_comp]

/-- Factor exchange on the canonical complex point space. -/
def swapMap : ProductSpace ⟶ ProductSpace :=
  SchemeBetti.map swapScheme.hom swapScheme_over

theorem swapMap_comp : swapMap ≫ swapMap = 𝟙 ProductSpace := by
  unfold swapMap
  rw [← SchemeBetti.map_comp]
  simp only [swapScheme_comp, SchemeBetti.map_id]

theorem swapMap_fst :
    swapMap ≫ SchemeBetti.map (projectiveLineProductFst ℂ)
      (projectiveLineProductFst_comp_structureMorphism ℂ) =
    SchemeBetti.map (projectiveLineProductSnd ℂ)
      (projectiveLineProductSnd_comp_structureMorphism ℂ) := by
  rw [swapMap, ← SchemeBetti.map_comp]
  simp only [swapScheme_fst]

theorem swapMap_snd :
    swapMap ≫ SchemeBetti.map (projectiveLineProductSnd ℂ)
      (projectiveLineProductSnd_comp_structureMorphism ℂ) =
    SchemeBetti.map (projectiveLineProductFst ℂ)
      (projectiveLineProductFst_comp_structureMorphism ℂ) := by
  rw [swapMap, ← SchemeBetti.map_comp]
  simp only [swapScheme_snd]

theorem swapMap_firstMap : swapMap ≫ firstMap = secondMap := by
  rw [firstMap, ← Category.assoc, swapMap_fst, secondMap]

theorem swapMap_secondMap : swapMap ≫ secondMap = firstMap := by
  rw [secondMap, ← Category.assoc, swapMap_snd, firstMap]

/-- Pullback of singular H² along the factor exchange. -/
def swap : ProductH2 →ₗ[ℚ] ProductH2 := (cohomologyPullback swapMap 2).hom

@[simp] theorem swap_first : swap firstClass = secondClass := by
  change (cohomologyPullback (SchemeBetti.map (projectiveLineProductFst ℂ)
    (projectiveLineProductFst_comp_structureMorphism ℂ)) 2 ≫
    cohomologyPullback swapMap 2) lineGenerator = secondClass
  rw [← cohomologyPullback_comp, swapMap_fst]
  rfl

@[simp] theorem swap_second : swap secondClass = firstClass := by
  change (cohomologyPullback (SchemeBetti.map (projectiveLineProductSnd ℂ)
    (projectiveLineProductSnd_comp_structureMorphism ℂ)) 2 ≫
    cohomologyPullback swapMap 2) lineGenerator = firstClass
  rw [← cohomologyPullback_comp, swapMap_snd]
  rfl

theorem swap_involutive : Function.Involutive swap := by
  intro z
  change (cohomologyPullback swapMap 2 ≫ cohomologyPullback swapMap 2) z = z
  rw [← cohomologyPullback_comp, swapMap_comp, cohomologyPullback_id]
  rfl

theorem swapMap_preimage_first : swapMap ⁻¹' firstFiber = secondFiber := by
  change (swapMap ≫ firstMap) ⁻¹' ProjectiveLinePointSupport.support = secondFiber
  rw [swapMap_firstMap, secondFiber]

theorem swapMap_preimage_second : swapMap ⁻¹' secondFiber = firstFiber := by
  change (swapMap ≫ secondMap) ⁻¹' ProjectiveLinePointSupport.support = firstFiber
  rw [swapMap_secondMap, firstFiber]

theorem swapMap_preimage_F : swapMap ⁻¹' F = F := by
  rw [F, Set.preimage_union, swapMap_preimage_first, swapMap_preimage_second, Set.union_comm]

/-- The same continuous map gives a pullback of the pair with complement of F. -/
def swapSupported : SingularSupports.Supported ProductSpace F 2 →ₗ[ℚ]
    SingularSupports.Supported ProductSpace F 2 :=
  SingularSupportsPullback.pullback swapMap swapMap_preimage_F.subset 2

theorem forget_swapSupported (γ : SingularSupports.Supported ProductSpace F 2) :
    SingularSupports.forget ProductSpace F 2 (swapSupported γ) =
      swap (SingularSupports.forget ProductSpace F 2 γ) :=
  LinearMap.congr_fun
    (SingularSupportsPullback.pullback_forget swapMap swapMap_preimage_F.subset 2) γ

@[simp] theorem swapSupported_firstLift : swapSupported firstLift = secondLift := by
  apply forget_bijective.1
  rw [forget_swapSupported, forget_firstLift, swap_first, forget_secondLift]

@[simp] theorem swapSupported_secondLift : swapSupported secondLift = firstLift := by
  apply forget_bijective.1
  rw [forget_swapSupported, forget_secondLift, swap_second, forget_firstLift]

theorem swapSupported_involutive : Function.Involutive swapSupported := by
  intro γ
  apply forget_bijective.1
  rw [forget_swapSupported, forget_swapSupported, swap_involutive]

end HodgeConjecture.ProjectiveLineProductGraph

end
