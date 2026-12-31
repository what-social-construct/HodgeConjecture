module

public import HodgeConjecture.Realization.Etale.RootPull
public import HodgeConjecture.Realization.Etale.DerivedExtPull

/-!
# The scheme pullback on finite Tate cohomology

The original map is obtained by transport through the big site. It agrees
with applying the exact inverse image to an extension and changing the two
endpoints. The coefficient comparison is invertible over any algebraically
closed ground field of characteristic zero.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleRuling

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

open CategoryTheory.Abelian EtaleCohomology EtaleTate DerivedCategory

attribute [local instance] HasDerivedCategory.standard smallGrothendieck grothendieck

variable {X Y : Scheme.{0}} (f : X ⟶ Y) (ℓ : ℕ) [Fact ℓ.Prime] (i n : ℕ)

def muPull : (inverseImage f).obj (smallMu ℓ n Y) ⟶ smallMu ℓ n X :=
  (inverseImage f).map (restrictMuIso ℓ n Y).inv ≫
    (restrictionPull f).app (mu ℓ n) ≫ (restrictMuIso ℓ n X).hom

theorem smallPull_eq (x : smallH ℓ i Y n) :
    smallPull ℓ i n f x =
      ((Ext.mk₀ (constantZPull f).hom).comp
        (x.mapExactFunctor (inverseImage f)) (zero_add i)).comp
          (Ext.mk₀ (muPull f ℓ n)) (add_zero i) := by
  obtain ⟨a, rfl⟩ := (stageEquiv ℓ i Y n).surjective x
  simp only [smallPull, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply]
  change (bigSmall X (mu ℓ n) i ((Ext.mk₀ (free.map f)).comp a (zero_add i))).comp
      (Ext.mk₀ (restrictMuIso ℓ n X).hom) (add_zero i) =
    ((Ext.mk₀ (constantZPull f).hom).comp
      (((bigSmall Y (mu ℓ n) i a).comp (Ext.mk₀ (restrictMuIso ℓ n Y).hom)
        (add_zero i)).mapExactFunctor (inverseImage f)) (zero_add i)).comp
          (Ext.mk₀ (muPull f ℓ n)) (add_zero i)
  rw [bigSmall_pull, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, muPull,
    ← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id]
  erw [(inverseImage f).map_id ((restrictSmall Y).obj (mu ℓ n)), Category.id_comp]

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (a : Y ⟶ Spec (.of k))

include a in
theorem muPull_isIso : IsIso (muPull f ℓ n) := by
  have := restrictionPull_mu a f ℓ n
  unfold muPull
  infer_instance

include a in
theorem smallPull_surjective_of_exactPlus
    (hs : Function.Surjective (fun x : derivedZ Y i ⟶ derivedRoots Y ℓ n ↦
      (exactPlus (inverseImage f)).map x)) :
    Function.Surjective (smallPull ℓ i n f) := by
  have := muPull_isIso f ℓ n a
  intro y
  obtain ⟨x, hx⟩ := mapExactFunctor_surjective_of_plus.{1} (inverseImage f)
    (smallZ Y) (smallMu ℓ n Y) i hs
    (((Ext.mk₀ (constantZPull f).inv).comp y (zero_add i)).comp
      (Ext.mk₀ (inv (muPull f ℓ n))) (add_zero i))
  refine ⟨x, ?_⟩
  rw [smallPull_eq]
  dsimp only at hx
  rw [hx]
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    IsIso.inv_hom_id, Ext.comp_mk₀_id, Ext.mk₀_comp_mk₀_assoc,
    Iso.hom_inv_id, Ext.mk₀_id_comp]

end HodgeConjecture.EtaleRuling
