module

public import HodgeConjecture.Realization.Etale.KummerObstruction

/-!
# The big-to-small comparison in degree zero

On sections, the comparison sends the free-sheaf representative to the
same section evaluated at the terminal étale scheme.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleCohomology

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Opposite

attribute [local instance] smallGrothendieck grothendieck

private theorem extendedZIso_hom (X : Scheme.{0}) :
    (extendedZIso X).hom = (extendedSections X (free.obj X)).symm
      (freeSections X (free.obj X) (𝟙 _)) := rfl

theorem bigSmall_freeSections (X : Scheme.{0}) (F : SiteSheaf)
    (u : F.obj.obj (op X)) :
    bigSmall X F 0 (Ext.mk₀ ((freeSections X F).symm u)) =
      (Sheaf.H.equiv₀ ((restrictSmall X).obj F)
        (MorphismProperty.Over.mkIdTerminal (@Etale) X)).symm u := by
  have hu : (extendedZIso X).hom ≫ (freeSections X F).symm u =
      (extendedSections X F).symm u := by
    apply (extendedSections X F).injective
    rw [extendedSections_comp, extendedZIso_hom, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      ← freeSections_comp, Category.id_comp, Equiv.apply_symm_apply]
  change (bigSmallAdj X).extEquiv ((Ext.mk₀ (extendedZIso X).hom).comp
    (Ext.mk₀ ((freeSections X F).symm u)) (zero_add 0)) = _
  rw [Ext.mk₀_comp_mk₀, hu, Adjunction.extEquiv_mk₀, extendedSections,
    Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  rfl

end HodgeConjecture.EtaleCohomology
