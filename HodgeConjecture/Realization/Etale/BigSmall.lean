module

public import HodgeConjecture.Realization.Etale.PointVanishing
public import HodgeConjecture.Realization.Etale.OverExtension
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction

/-!
# Cohomology over X on the big site equals cohomology on its small étale site

Both the free sheaf on the represented scheme and the extension of the
constant small sheaf ℤ represent sections over X. The resulting isomorphism
and the exact adjunction compare Ext in every degree, naturally in coefficients.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleCohomology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

variable (X : Scheme.{0})

local instance smallGrothendieck : IsGrothendieckAbelian.{1} (smallSheaf X) := by
  have : EssentiallySmall.{1} X.Etale := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _

attribute [local instance] grothendieck

abbrev smallZ : smallSheaf X :=
  (constantSheaf X.smallEtaleTopology Ab.{1}).obj (AddCommGrpCat.of (ULift.{1} ℤ))

/-- The adjunction followed by evaluation at the terminal étale X-scheme. -/
def extendedSections (F : SiteSheaf) :
    ((extendToBig X).obj (smallZ X) ⟶ F) ≃ F.obj.obj (op X) :=
  ((bigSmallAdj X).homEquiv _ F).trans
    (((constantSheafAdj X.smallEtaleTopology Ab.{1}
      (MorphismProperty.Over.mkIdTerminal (@Etale) X)).homEquiv _ _).trans
        (AddCommGrpCat.uliftZMultiplesAddEquiv _).toEquiv)

theorem extendedSections_comp {F G : SiteSheaf}
    (f : (extendToBig X).obj (smallZ X) ⟶ F) (g : F ⟶ G) :
    extendedSections X G (f ≫ g) = g.hom.app _ (extendedSections X F f) := by
  simp only [extendedSections, Equiv.trans_apply, Adjunction.homEquiv_naturality_right]
  rfl

/-- Yoneda identifies the two sheaves representing sections over X. -/
def extendedZIso : (extendToBig X).obj (smallZ X) ≅ free.obj X := by
  refine Iso.unop (Coyoneda.fullyFaithful.preimageIso
    (NatIso.ofComponents (fun F ↦ Equiv.toIso
      ((freeSections X F).trans (extendedSections X F).symm)) ?_))
  intro F G g
  apply ConcreteCategory.hom_ext
  intro f
  change (extendedSections X G).symm (freeSections X G (f ≫ g)) =
    (extendedSections X F).symm (freeSections X F f) ≫ g
  apply (extendedSections X G).injective
  rw [Equiv.apply_symm_apply, extendedSections_comp, Equiv.apply_symm_apply, freeSections_comp]

/-- Absolute big-site cohomology compared with Mathlib's small-site sheaf cohomology. -/
def bigSmall (F : SiteSheaf) (i : ℕ) :
    H F i X ≃+ Sheaf.H.{1} ((restrictSmall X).obj F) i :=
  (((extFunctor.{1} i).mapIso (extendedZIso X).op).app F).addCommGroupIsoToAddEquiv.trans
    (bigSmallAdj X).extEquiv

theorem bigSmall_natural {F G : SiteSheaf} (g : F ⟶ G) (i : ℕ) (x : H F i X) :
    bigSmall X G i (((cohomology i).map g).app (op X) x) =
      Sheaf.H.map ((restrictSmall X).map g) i (bigSmall X F i x) := by
  let e := (extFunctor.{1} i).mapIso (extendedZIso X).op
  refine Eq.trans ?_ ((bigSmallAdj X).extEquiv_naturality_right₀ (e.hom.app F x) g)
  exact congrArg (bigSmallAdj X).extEquiv
    (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (e.hom.naturality g)) x)

end HodgeConjecture.EtaleCohomology
