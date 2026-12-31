module

public import HodgeConjecture.Realization.Etale.ConstantPull
public import HodgeConjecture.Realization.Etale.SmallPullComparison
public import HodgeConjecture.Realization.Etale.BigSmallGenerator
public import HodgeConjecture.Realization.Etale.ExtPullSquare

/-!
# Pullback on big and small étale cohomology

The map on terminal charts sends the universal section over X to the
restriction of the universal section over Y. This identifies the geometric
map in the comparison of Ext groups in all degrees.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleCohomology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

open CategoryTheory.Abelian

attribute [local instance] smallGrothendieck grothendieck

variable {X Y : Scheme.{0}} (f : X ⟶ Y)

theorem constantSections_pull (M : Ab.{1}) (F : SiteSheaf)
    (w : constAb Y M ⟶ (restrictSmall Y).obj F) :
    constantSections X M ((restrictSmall X).obj F)
      ((constantPull f M).hom ≫ (inverseImage f).map w ≫ (restrictionPull f).app F) =
    constantSections Y M ((restrictSmall Y).obj F) w ≫ F.obj.map f.op := by
  rw [constantPull_comp]
  erw [(inverseImageAdj f).homEquiv_naturality_left w ((restrictionPull f).app F),
    restrictionPull_adj, constantSections_comp, Category.assoc]
  apply congrArg (_ ≫ ·)
  change F.obj.map ((changeProjection f).app (terminalChart Y)).op ≫
    F.obj.map (terminalChange f).hom.left.op = _
  rw [← Functor.map_comp, ← op_comp, terminalChange_projection]

abbrev constantZPull : smallZ X ≅ (inverseImage f).obj (smallZ Y) :=
  constantPull f (AddCommGrpCat.of (ULift.{1} ℤ))

private theorem generator_section (T : Scheme.{0}) :
    AddCommGrpCat.uliftZMultiplesAddEquiv _
      (constantSections T _ _ (smallGenerator T)) =
      freeSections T (free.obj T) (𝟙 _) := by
  change extendedSections T (free.obj T) ((extendedSections T (free.obj T)).symm
    (freeSections T (free.obj T) (𝟙 _))) = _
  exact Equiv.apply_symm_apply _ _

theorem generator_pull :
    (constantZPull f).hom ≫ (inverseImage f).map (smallGenerator Y) ≫
      (restrictionPull f).app (free.obj Y) =
    smallGenerator X ≫ (restrictSmall X).map (free.map f) := by
  apply (constantSections X (AddCommGrpCat.of (ULift.{1} ℤ)) _).injective
  rw [constantZPull, constantSections_pull, constantSections_comp]
  apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
  change (free.obj Y).obj.map f.op (AddCommGrpCat.uliftZMultiplesAddEquiv _
      (constantSections Y _ _ (smallGenerator Y))) =
    (free.map f).hom.app (op X) (AddCommGrpCat.uliftZMultiplesAddEquiv _
      (constantSections X _ _ (smallGenerator X)))
  erw [generator_section Y, generator_section X, ← freeSections_pull, ← freeSections_comp,
    Category.id_comp, Category.comp_id]

theorem bigSmall_pull (F : SiteSheaf) (i : ℕ) (x : Ext.{1} (free.obj Y) F i) :
    bigSmall X F i ((Ext.mk₀ (free.map f)).comp x (zero_add i)) =
      ((Ext.mk₀ (constantZPull f).hom).comp
        ((bigSmall Y F i x).mapExactFunctor (inverseImage f)) (zero_add i)).comp
          (Ext.mk₀ ((restrictionPull f).app F)) (add_zero i) := by
  rw [bigSmall_apply_smallGenerator, bigSmall_apply_smallGenerator]
  exact extPull_square (restrictionPull f) _ _ _ _ (generator_pull f) x

theorem bigPull_surjective (F : SiteSheaf) (i : ℕ) [IsIso ((restrictionPull f).app F)]
    (hs : Function.Surjective (fun z : Ext.{1} (smallZ Y) ((restrictSmall Y).obj F) i ↦
      z.mapExactFunctor (inverseImage f))) :
    Function.Surjective (fun x : Ext.{1} (free.obj Y) F i ↦
      (Ext.mk₀ (free.map f)).comp x (zero_add i)) :=
  extPull_surjective (restrictionPull f) _ _ _ _ (generator_pull f)
    (smallGenerator_bijective Y F i) (smallGenerator_bijective X F i) hs

end HodgeConjecture.EtaleCohomology
