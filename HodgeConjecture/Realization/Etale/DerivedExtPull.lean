module

public import HodgeConjecture.Realization.Etale.DerivedFieldPull
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Surjectivity for an exact functor on Ext

An exact functor acts on bounded-below derived categories. Surjectivity on
maps from the single complex in degree i to the single complex in degree zero
passes to Ext via the shift isomorphism and the derived description of the
map on Ext.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory

universe w

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

namespace HodgeConjecture.EtaleRuling

section

variable [HasDerivedCategory C] [HasDerivedCategory D]

/-- Restrict the derived functor of an exact functor to bounded-below objects. -/
def exactPlus : Plus C ⥤ Plus D :=
  DerivedCategory.TStructure.t.plus.lift (Plus.ι ⋙ L.mapDerivedCategory) (by
    rintro ⟨X, n, K, e, hK⟩
    exact ⟨n, (L.mapHomologicalComplex (.up ℤ)).obj K,
      L.mapDerivedCategory.mapIso e ≪≫ L.mapDerivedCategoryFactors.app K, inferInstance⟩)

/-- Including the bounded-below image recovers the unbounded derived functor. -/
def exactPlusCompιIso :
    (exactPlus L) ⋙ Plus.ι ≅ Plus.ι ⋙ L.mapDerivedCategory :=
  Iso.refl _

end

attribute [local instance] HasDerivedCategory.standard

private theorem shiftedHom_map_surjective
    {U V : Type*} [Category* U] [Category* V] [HasShift U ℤ] [HasShift V ℤ]
    (F : U ⥤ V) [F.CommShift ℤ] {X Y Z : U} (i : ℤ) (e : X⟦i⟧ ≅ Z)
    (hs : Function.Surjective (F.map : (X ⟶ Y) → _)) :
    Function.Surjective (fun a : ShiftedHom Z Y i ↦ a.map F) := by
  intro g
  obtain ⟨a, ha⟩ := (shiftFunctor V i).map_surjective
    ((F.commShiftIso i).inv.app X ≫ F.map e.hom ≫ g)
  obtain ⟨f, rfl⟩ := hs a
  refine ⟨e.inv ≫ f⟦i⟧', ?_⟩
  change F.map (e.inv ≫ f⟦i⟧') ≫ (F.commShiftIso i).hom.app Y = g
  rw [Functor.map_comp, Category.assoc, F.commShiftIso_hom_naturality, ha]
  simp

variable [HasExt.{w} C] [HasExt.{w} D]

/-- Surjectivity between these two single complexes suffices for surjectivity on Ext. -/
theorem mapExactFunctor_surjective_of_derived (Z A : C) (i : ℕ)
    (hs : Function.Surjective (fun a : (singleFunctor C (i : ℤ)).obj Z ⟶
      (singleFunctor C 0).obj A ↦ L.mapDerivedCategory.map a)) :
    Function.Surjective (fun a : Ext.{w} Z A i ↦ a.mapExactFunctor L) := by
  intro b
  let s := ((singleFunctors C).shiftIso (i : ℤ) 0 i (by simp)).app Z
  let e := L.mapDerivedCategorySingleFunctor 0
  obtain ⟨m, hm⟩ := shiftedHom_map_surjective L.mapDerivedCategory (i : ℤ) s hs
    (e.hom.app Z ≫ b.hom ≫ (e.inv.app A)⟦(i : ℤ)⟧')
  obtain ⟨a, rfl⟩ := Ext.homEquiv.surjective m
  refine ⟨a, Ext.ext ?_⟩
  change a.hom.map L.mapDerivedCategory = _ at hm
  rw [Ext.mapExactFunctor_hom, hm]
  simp [e, ← Functor.map_comp]

/-- Surjectivity in D⁺ for an exact functor implies surjectivity on Ext. -/
theorem mapExactFunctor_surjective_of_plus (Z A : C) (i : ℕ)
    (hs : Function.Surjective (fun a : (Plus.singleFunctor C (i : ℤ)).obj Z ⟶
      (Plus.singleFunctor C 0).obj A ↦ (exactPlus L).map a)) :
    Function.Surjective (fun a : Ext.{w} Z A i ↦ a.mapExactFunctor L) := by
  apply mapExactFunctor_surjective_of_derived L Z A i
  intro g
  let X := (Plus.singleFunctor C (i : ℤ)).obj Z
  let Y := (Plus.singleFunctor C 0).obj A
  obtain ⟨b, hb⟩ := Plus.ι.map_surjective
    (X := (exactPlus L).obj X) (Y := (exactPlus L).obj Y) g
  obtain ⟨a, rfl⟩ := hs b
  exact ⟨Plus.ι.map a, hb⟩

end HodgeConjecture.EtaleRuling
