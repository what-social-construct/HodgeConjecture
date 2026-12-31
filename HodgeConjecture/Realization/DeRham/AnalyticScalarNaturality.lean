module

public import HodgeConjecture.SheafCohomology.DerivedScalarRestrictionNaturality

/-!
# Naturality of the original change-of-coefficients comparison

We use the same injective resolution and the same nonnegative extension
as the tensor comparison in the geometric Hodge filtration.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory HomologicalComplex

namespace HodgeConjecture

private theorem pasteSquares {C : Type*} [Category* C]
    {A B D A' B' D' : C}
    {a : A ⟶ A'} {b : B ⟶ B'} {d : D ⟶ D'}
    {f : A ⟶ B} {g : B ⟶ D} {f' : A' ⟶ B'} {g' : B' ⟶ D'}
    (h : a ≫ f' = f ≫ b) (k : b ≫ g' = g ≫ d) :
    a ≫ f' ≫ g' = (f ≫ g) ≫ d := by
  rw [← Category.assoc, h, Category.assoc, k, Category.assoc]

private theorem invertSquare {C : Type*} [Category* C]
    {A B A' B' : C} {a : A ⟶ A'} {b : B ⟶ B'}
    (e : A ≅ B) (e' : A' ≅ B')
    (h : a ≫ e'.hom = e.hom ≫ b) : b ≫ e'.inv = e.inv ≫ a := by
  rw [eq_comm, Iso.inv_comp_eq, ← Category.assoc, ← h]
  simp

universe u

namespace SheafHypercohomology

variable (k : Type u) [CommRing k] (X : TopCat.{u})

attribute [local instance] HasDerivedCategory.standard

/-- The isomorphism from a single sheaf to ordinary derived sections
respects actual sheaf morphisms. -/
theorem singleIsoRightDerived_hom_naturality
    {M N : TopCat.Sheaf (ModuleCat.{u} k) X} (g : M ⟶ N) (n : ℕ) :
    hypercohomologyMap k X ((CochainComplex.single₀ _).map g) (n : ℤ) ≫
      (singleIsoRightDerived k X N n).hom =
    (singleIsoRightDerived k X M n).hom ≫ ((globalSections k X).rightDerived n).map g := by
  let Γ := globalSections k X
  let I := injectiveResolution M
  let J := injectiveResolution N
  let φ := InjectiveResolution.desc g J I
  let ψ := (Γ.mapCochainComplexPlus.map (nonnegativeMap k X φ)).hom
  let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} k) (n : ℤ)
  have h₁ := congrArg (fun t ↦ H.map t) (injectiveResolutionDerivedIso_hom_naturality k X g)
  simp only [Functor.map_comp] at h₁
  have h₂ := (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} k) (n : ℤ)).hom.naturality ψ
  have h₃ := invertSquare (nonnegativeSectionsHomologyIso k X I.cocomplex n)
    (nonnegativeSectionsHomologyIso k X J.cocomplex n)
    (nonnegativeSectionsHomologyIso_hom_naturality k X φ n)
  have h₄ := (I.isoRightDerivedObj_inv_naturality g J φ
    (InjectiveResolution.desc_commutes_zero g J I) Γ n).symm
  have h := pasteSquares h₁ (pasteSquares h₂ (pasteSquares h₃ h₄))
  simp only [singleIsoRightDerived, BoundedBelowDerived.singleHypercohomologyIsoRightDerived,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  simp only [nonnegativeSectionsHomologyIso, Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv,
    Category.assoc] at h
  exact h

end SheafHypercohomology

namespace SheafCohomology.ScalarRestriction

open SheafHypercohomology

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (X : TopCat.{u})

attribute [local instance] HasDerivedCategory.standard

/-- The actual restriction-of-scalars isomorphism commutes with every
map of coefficient sheaves, in particular multiplication by a complex number. -/
theorem cohomologyIso_hom_naturality
    {F G : TopCat.Sheaf (ModuleCat.{u} S) X} (g : F ⟶ G) (n : ℕ) :
    ((globalSections R X).rightDerived n).map ((sheaves f X).map g) ≫
        (cohomologyIso f X G n).hom =
      (cohomologyIso f X F n).hom ≫ (ModuleCat.restrictScalars f).map
        (((globalSections S X).rightDerived n).map g) := by
  let T := sheaves f X
  let U := ModuleCat.restrictScalars f
  let Γ := globalSections S X
  let I := injectiveResolution F
  let J := injectiveResolution G
  let φ := InjectiveResolution.desc g J I
  let K := (T.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let L := (T.mapHomologicalComplex (.up ℕ)).obj J.cocomplex
  let ψ := (T.mapHomologicalComplex (.up ℕ)).map φ
  have hK (i : ℕ) : (K.X i).IsFlasque := injective_isFlasque f X (I.cocomplex.X i)
  have hL (i : ℕ) : (L.X i).IsFlasque := injective_isFlasque f X (J.cocomplex.X i)
  have h₁ := invertSquare (singleIsoRightDerived R X (T.obj F) n)
    (singleIsoRightDerived R X (T.obj G) n)
    (singleIsoRightDerived_hom_naturality R X (T.map g) n)
  have h₂ := restrictedResolutionHypercohomology_naturality f X g (n : ℤ)
  have h₃ := complexHomologyIsoHypercohomology_inv_naturality R X ψ hK hL (n : ℤ)
  have h₄ := invertSquare (nonnegativeSectionsHomologyIso R X K n)
    (nonnegativeSectionsHomologyIso R X L n)
    (nonnegativeSectionsHomologyIso_hom_naturality R X ψ n)
  have h₅ := (I.isoRightDerivedObj_inv_naturality g J φ
    (InjectiveResolution.desc_commutes_zero g J I) (Γ ⋙ U) n).symm
  have h₆ := invertSquare (BoundedBelowDerived.rightDerivedPostcomposeIso Γ U F n)
    (BoundedBelowDerived.rightDerivedPostcomposeIso Γ U G n)
    (globalSections_rightDerivedPostcomposeIso_hom_naturality f X g n)
  have h := pasteSquares h₁ (pasteSquares h₂ (pasteSquares h₃ (pasteSquares h₄
    (pasteSquares h₅ h₆))))
  exact h

end SheafCohomology.ScalarRestriction

end HodgeConjecture
