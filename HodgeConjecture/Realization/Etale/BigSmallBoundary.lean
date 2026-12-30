module

public import HodgeConjecture.Realization.Etale.KummerObstruction

/-!
# Connecting morphisms under the big to small site comparison

The adjunction is natural for Ext classes of every degree. In particular
the class of a coefficient extension goes to the class of the restricted
sequence, with no change of sign.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleCohomology

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Opposite

attribute [local instance] smallGrothendieck grothendieck

variable (X : Scheme.{0})

/-- Change sites after postcomposition by a coefficient extension. -/
theorem bigSmall_postcomp {F G : SiteSheaf} {i j k : ℕ} (x : H F i X)
    (e : Ext.{1} F G j) (h : i + j = k) :
    bigSmall X G k (Ext.comp x e h) =
      (bigSmall X F i x).comp (e.mapExactFunctor (restrictSmall X)) h := by
  let t := Ext.mk₀ (extendedZIso X).hom
  change (bigSmallAdj X).extEquiv (t.comp (Ext.comp x e h) (zero_add k)) =
    ((bigSmallAdj X).extEquiv (t.comp x (zero_add i))).comp _ _
  rw [← Ext.comp_assoc t _ _ (zero_add i) h (by rw [zero_add, h])]
  exact (bigSmallAdj X).extEquiv_naturality_right _ _ h

/-- This covers degree zero and the next connecting homomorphism with the
same conventions as the long exact sequence on the small site. -/
theorem bigSmall_boundary {S : ShortComplex SiteSheaf} (hs : S.ShortExact)
    (i : ℕ) (x : H S.X₃ i X) :
    bigSmall X S.X₁ (i + 1) (Ext.comp x hs.extClass rfl) =
      Sheaf.H.δ (hs.map_of_exact (restrictSmall X)) i (i + 1) rfl (bigSmall X S.X₃ i x) := by
  rw [bigSmall_postcomp, Ext.mapExactFunctor_extClass]
  rfl

/-- A coefficient map which becomes an isomorphism on the small site
acts bijectively on big-site cohomology over this object. -/
theorem bijective_of_restrict_iso {F G : SiteSheaf} (q : F ⟶ G)
    (hq : IsIso ((restrictSmall X).map q)) (i : ℕ) :
    Function.Bijective (((cohomology i).map q).app (op X)) := by
  let e := EtaleTate.changeCoefficients i X (asIso ((restrictSmall X).map q))
  let b := ((bigSmall X F i).trans e).trans (bigSmall X G i).symm
  have eq (x : H F i X) : ((cohomology i).map q).app (op X) x = b x := by
    apply (bigSmall X G i).injective
    rw [bigSmall_natural, show b x = (bigSmall X G i).symm (e (bigSmall X F i x)) by rfl,
      AddEquiv.apply_symm_apply]
    rfl
  rw [funext eq]
  exact b.bijective

end HodgeConjecture.EtaleCohomology
