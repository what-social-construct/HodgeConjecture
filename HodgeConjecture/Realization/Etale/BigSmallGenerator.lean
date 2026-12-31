module

public import HodgeConjecture.Realization.Etale.BigSmallZero

/-!
# The generator of the comparison between étale sites

The big-to-small comparison restricts the Ext class and precomposes with
the section of the restricted free sheaf represented by the identity of X.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleCohomology

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Opposite

attribute [local instance] smallGrothendieck grothendieck

/-- The adjoint of the isomorphism between the two objects representing sections. -/
def smallGenerator (X : Scheme.{0}) : smallZ X ⟶ (restrictSmall X).obj (free.obj X) :=
  (bigSmallAdj X).homEquiv _ _ (extendedZIso X).hom

theorem bigSmall_apply_smallGenerator (X : Scheme.{0}) (F : SiteSheaf) (i : ℕ)
    (x : Ext.{1} (free.obj X) F i) :
    bigSmall X F i x = (Ext.mk₀ (smallGenerator X)).comp
      (x.mapExactFunctor (restrictSmall X)) (zero_add i) := by
  change (bigSmallAdj X).extEquiv
    ((Ext.mk₀ (extendedZIso X).hom).comp x (zero_add i)) = _
  rw [Adjunction.extEquiv_naturality_right, Adjunction.extEquiv_mk₀]
  rfl

theorem smallGenerator_bijective (X : Scheme.{0}) (F : SiteSheaf) (i : ℕ) :
    Function.Bijective (fun x : Ext.{1} (free.obj X) F i ↦
      (Ext.mk₀ (smallGenerator X)).comp (x.mapExactFunctor (restrictSmall X)) (zero_add i)) := by
  simp only [← bigSmall_apply_smallGenerator]
  exact (bigSmall X F i).bijective

/-- Under the free-sheaf equivalence, precomposition is restriction of sections. -/
theorem freeSections_pull {X Y : Scheme.{0}} (f : X ⟶ Y) (F : SiteSheaf) (a : free.obj Y ⟶ F) :
    freeSections X F (free.map f ≫ a) = F.obj.map f.op (freeSections Y F a) := by
  let adj := (AddCommGrpCat.adj.whiskerRight Scheme.{0}ᵒᵖ).comp
    (sheafificationAdjunction Scheme.etaleTopology Ab.{1})
  erw [freeSections, Equiv.trans_apply, adj.homEquiv_naturality_left (uliftYoneda.{1}.map f)]
  exact (uliftYonedaEquiv_naturality (adj.homEquiv _ F a) f.op).symm

end HodgeConjecture.EtaleCohomology
