module

public import HodgeConjecture.Realization.Etale.PointVanishing
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Sites.SheafQuasiCompact
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Lifting through an étale sheaf epimorphism over an affine

Any section over Spec R lifts after one surjective étale morphism Spec S → Spec R.
Take a finite affine refinement of a covering family that supplies local lifts,
and assemble the lifts on its disjoint union.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleCohomology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

/-- The restriction map to the components of a disjoint union is bijective. -/
theorem sigma_sections_bijective (F : SiteSheaf) {I : Type} (X : I → Scheme.{0}) :
    Function.Bijective (fun y : F.obj.obj (op (∐ X)) ↦
      fun i ↦ F.obj.map (Sigma.ι X i).op y) := by
  let T := F.obj ⋙ forget Ab.{1}
  have h := (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget Ab.{1})).mp F.property
  have hz : Presieve.IsSheaf Scheme.zariskiTopology T :=
    Presieve.isSheaf_of_le _ Scheme.zariskiTopology_le_etaleTopology
      ((isSheaf_iff_isSheaf_of_type _ _).mp h)
  have : PreservesLimitsOfShape (Discrete I) T :=
    preservesLimitsOfShape_discrete_of_isSheaf_zariskiTopology hz
  let A := fun i ↦ op (X i)
  let e := T.mapIso (opCoproductIsoProduct X) ≪≫ PreservesProduct.iso T A ≪≫
    Types.productIso (fun i ↦ T.obj (A i))
  change Function.Bijective (fun y : T.obj (op (∐ X)) ↦ fun i ↦ T.map (Sigma.ι X i).op y)
  have he (i : I) : e.hom ≫ (↾fun f ↦ f i) = T.map (Sigma.ι X i).op := by
    simp only [e, Iso.trans_hom, Functor.mapIso_hom, Category.assoc, Types.productIso_hom_comp_eval,
      PreservesProduct.iso_hom, piComparison_comp_π, ← T.map_comp]
    exact congrArg T.map (opCoproductIsoProduct_hom_comp_π (Z := X) i)
  convert e.toEquiv.bijective using 1
  funext y i
  exact (ConcreteCategory.congr_hom (he i) y).symm

/-- Sections in the image sieve on all summands are also in the image sieve
on the coproduct, by gluing the chosen lifts. -/
theorem imageSieve_sigma {G H : SiteSheaf} (g : G ⟶ H) {U : Scheme.{0}}
    (x : H.obj.obj (op U)) {I : Type} {X : I → Scheme.{0}} (p : ∀ i, X i ⟶ U)
    (hp : ∀ i, Presheaf.imageSieve g.hom x (p i)) :
    Presheaf.imageSieve g.hom x (Sigma.desc p) := by
  change ∀ i, ∃ y, g.hom.app (op (X i)) y = H.obj.map (p i).op x at hp
  choose y hy using hp
  obtain ⟨w, hw⟩ := (sigma_sections_bijective G X).surjective y
  refine ⟨w, (sigma_sections_bijective H X).injective ?_⟩
  funext i
  dsimp only
  have hwi : G.obj.map (Sigma.ι X i).op w = y i := congrFun hw i
  rw [← NatTrans.naturality_apply, hwi, hy i]
  symm
  erw [← AddCommGrpCat.comp_apply, ← H.obj.map_comp, ← op_comp, Sigma.ι_comp_desc]

/-- Lift any section over an affine through an epi of abelian sheaves, after a
single surjective étale affine base change. -/
theorem affine_lift {G H : SiteSheaf} (g : G ⟶ H) [Epi g]
    {R : CommRingCat.{0}} (x : H.obj.obj (op (Spec R))) :
    ∃ (S : CommRingCat.{0}) (f : R ⟶ S), Surjective (Spec.map f) ∧ Etale (Spec.map f) ∧
      ∃ y, g.hom.app (op (Spec S)) y = H.obj.map (Spec.map f).op x := by
  have hs : Sheaf.IsLocallySurjective g :=
    (Sheaf.isLocallySurjective_iff_epi' Ab.{1} g).mpr inferInstance
  have : Presheaf.IsLocallySurjective Scheme.etaleTopology g.hom := hs
  have hm := Presheaf.imageSieve_mem Scheme.etaleTopology g.hom (U := op (Spec R)) x
  obtain ⟨𝒰, hle⟩ := (Scheme.mem_grothendieckTopology_iff (P := @Etale)).mp hm
  have : QuasiCompactCover 𝒰.toPreZeroHypercover :=
    QuasiCompactCover.of_isOpenMap fun i ↦ (𝒰.f i).isOpenMap
  obtain ⟨𝒱, a, hfin, _⟩ := QuasiCompactCover.exists_hom.{0} 𝒰
  have hf : Finite 𝒱.cover.I₀ := hfin
  have hp : ∀ i, Presheaf.imageSieve g.hom x (𝒱.cover.f i) := by
    intro i
    rw [← a.w₀ i]
    exact (Presheaf.imageSieve g.hom x).downward_closed (hle _ _ ⟨a.s₀ i⟩) _
  let Y := ∐ 𝒱.cover.X
  let p : Y ⟶ Spec R := Sigma.desc 𝒱.cover.f
  have : ∀ i, IsAffine (𝒱.cover.X i) := fun i ↦ inferInstanceAs (IsAffine (Spec _))
  have : IsAffine Y := by dsimp [Y]; infer_instance
  have : Etale p := 𝒱.cover.sigma.map_prop default
  have : Surjective p := inferInstanceAs (Surjective (Sigma.desc 𝒱.cover.f))
  obtain ⟨f, hf⟩ := Spec.map_surjective (Y.isoSpec.inv ≫ p)
  refine ⟨_, f, ?_, ?_, ?_⟩
  · rw [hf]
    infer_instance
  · rw [hf]
    infer_instance
  · change Presheaf.imageSieve g.hom x (Spec.map f)
    rw [hf]
    exact (Presheaf.imageSieve g.hom x).downward_closed
      (imageSieve_sigma g x 𝒱.cover.f hp) Y.isoSpec.inv

end HodgeConjecture.EtaleCohomology
