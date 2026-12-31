module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction

/-!
# Pullback on Ext through a comparison square

A comparison between exact functors carries a commuting square of
representing objects to a commuting square in every degree. When the
comparison maps are invertible this transports surjectivity.
-/

@[expose] public section

set_option autoImplicit false

universe w

namespace HodgeConjecture.EtaleCohomology

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasExt.{w} C] [HasExt.{w} D] [HasExt.{w} E]
  {R : C ⥤ D} {S : C ⥤ E} {L : D ⥤ E}
  [R.Additive] [S.Additive] [L.Additive]
  [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  [PreservesFiniteLimits S] [PreservesFiniteColimits S]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  (θ : R ⋙ L ⟶ S) {Z : D} {W : E} {P Q A : C} {i : ℕ}
  (u : Z ⟶ R.obj P) (v : W ⟶ S.obj Q) (p : Q ⟶ P)

/-- Naturality of pullback after comparing two exact functors. -/
theorem extPull_square (e : W ⟶ L.obj Z)
    (h : e ≫ L.map u ≫ θ.app P = v ≫ S.map p) (x : Ext.{w} P A i) :
    (Ext.mk₀ v).comp (((Ext.mk₀ p).comp x (zero_add i)).mapExactFunctor S) (zero_add i) =
      ((Ext.mk₀ e).comp
        (((Ext.mk₀ u).comp (x.mapExactFunctor R) (zero_add i)).mapExactFunctor L)
        (zero_add i)).comp (Ext.mk₀ (θ.app A)) (add_zero i) := by
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero, ← Ext.comp_mapExactFunctor,
    Ext.mapExactFunctor_comp_mk₀_natTransApp, Ext.mk₀_comp_mk₀_assoc, Category.assoc, h]

/-- Transfer surjectivity through comparison bijections and isomorphisms. -/
theorem extPull_surjective (e : W ≅ L.obj Z) [IsIso (θ.app A)]
    (h : e.hom ≫ L.map u ≫ θ.app P = v ≫ S.map p)
    (hu : Function.Bijective (fun x : Ext.{w} P A i ↦
      (Ext.mk₀ u).comp (x.mapExactFunctor R) (zero_add i)))
    (hv : Function.Bijective (fun y : Ext.{w} Q A i ↦
      (Ext.mk₀ v).comp (y.mapExactFunctor S) (zero_add i)))
    (hL : Function.Surjective (fun z : Ext.{w} Z (R.obj A) i ↦ z.mapExactFunctor L)) :
    Function.Surjective (fun x : Ext.{w} P A i ↦ (Ext.mk₀ p).comp x (zero_add i)) := by
  intro y
  let b := (Ext.mk₀ v).comp (y.mapExactFunctor S) (zero_add i)
  obtain ⟨z, hz⟩ := hL (((Ext.mk₀ e.inv).comp b (zero_add i)).comp
    (Ext.mk₀ (inv (θ.app A))) (add_zero i))
  obtain ⟨x, rfl⟩ := hu.surjective z
  refine ⟨x, hv.injective ?_⟩
  dsimp only at hz ⊢
  rw [extPull_square θ u v p e.hom h, hz]
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    IsIso.inv_hom_id, Ext.comp_mk₀_id, Ext.mk₀_comp_mk₀_assoc, e.hom_inv_id_assoc, b]

end HodgeConjecture.EtaleCohomology
