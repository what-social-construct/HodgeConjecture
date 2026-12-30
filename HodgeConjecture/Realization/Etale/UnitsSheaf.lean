module

public import HodgeConjecture.Realization.Etale.KummerUnits
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.CategoryTheory.Sites.Subcanonical

/-!
# Global units satisfy étale descent

Global sections tested against a commutative ring are represented by
its spectrum. Forgetting to monoids and passing to units are both
right adjoints, hence preserve descent. Changing to additive notation
and lifting the coefficient universe also preserve limits.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleTate

open AlgebraicGeometry CategoryTheory Opposite

theorem gamma_isSheaf : Presheaf.IsSheaf Scheme.etaleTopology Scheme.Γ.{0} := by
  have : Scheme.etaleTopology.{0}.Subcanonical :=
    .of_le Scheme.etaleTopology_le_proetaleTopology
  intro R
  refine (Presieve.isSheaf_iff_of_nat_equiv (P₂ := yoneda.obj (Spec R))
    (fun X ↦ (opEquiv (Scheme.Γ.rightOp.obj X) (op R)).symm.trans
      (ΓSpec.adjunction.homEquiv X (op R))) ?_).mpr ?_
  · intro X Y f x
    exact ΓSpec.adjunction.homEquiv_naturality_left f x.op
  · exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj (Spec R))

theorem units_isSheaf : Presheaf.IsSheaf Scheme.etaleTopology unitsPresheaf := by
  let U := forget₂ CommRingCat.{0} CommMonCat ⋙ CommMonCat.units ⋙
    commGroupAddCommGroupEquivalence.functor ⋙ AddCommGrpCat.uliftFunctor.{1}
  exact Presheaf.isSheaf_comp_of_isSheaf _ _ U gamma_isSheaf

/-- Evaluate the sheafified coefficient using actual global units. -/
def bigUnitsIso : bigUnits ≅ (⟨unitsPresheaf, units_isSheaf⟩ : EtaleCohomology.SiteSheaf) :=
  (sheafificationIso (⟨unitsPresheaf, units_isSheaf⟩ : EtaleCohomology.SiteSheaf)).symm

end HodgeConjecture.EtaleTate
