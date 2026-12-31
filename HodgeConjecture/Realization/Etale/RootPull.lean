module

public import HodgeConjecture.Realization.Etale.RootCover
public import HodgeConjecture.Realization.Etale.SheafifySections
public import HodgeConjecture.Realization.Etale.BigSmallPull

/-!
# Pulling back finite roots of unity

Over an algebraically closed field of characteristic zero the constant
description is functorial in the scheme. Consequently the actual comparison
from the inverse image of the restricted big sheaf is invertible.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleCohomology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

open EtaleTate

variable {k : Type} [Field k] {X Y : Scheme.{0}}

abbrev rootGroup (k : Type) [Field k] (m : ℕ) :=
  (rootsPresheaf m).obj (op (Spec (.of k)))

def rootComparison (a : Y ⟶ Spec (.of k)) (m : ℕ) :
    constAb Y (rootGroup k m) ⟶
      (restrictSmall Y).obj ((presheafToSheaf Scheme.etaleTopology Ab.{1}).obj (rootsPresheaf m)) :=
  (presheafToSheaf Y.smallEtaleTopology Ab.{1}).map (rootConstants a m) ≫
    ((restrictSheafifyIso Y).app (rootsPresheaf m)).inv

theorem rootComparison_section (a : Y ⟶ Spec (.of k)) (m : ℕ) :
    constantSections Y _ _ (rootComparison a m) =
      (rootsPresheaf m).map a.op ≫ (toSheafify Scheme.etaleTopology (rootsPresheaf m)).app (op Y) := by
  refine (sheafifySections Y _ _ (rootConstants a m)).trans ?_
  change (rootsPresheaf m).map (𝟙 Y ≫ a).op ≫ _ = _
  rw [Category.id_comp]

theorem rootComparison_pull (a : Y ⟶ Spec (.of k)) (f : X ⟶ Y) (m : ℕ) :
    (constantPull f (rootGroup k m)).hom ≫ (inverseImage f).map (rootComparison a m) ≫
      (restrictionPull f).app ((presheafToSheaf Scheme.etaleTopology Ab.{1}).obj
        (rootsPresheaf m)) = rootComparison (f ≫ a) m := by
  apply (constantSections X (rootGroup k m) _).injective
  rw [constantSections_pull, rootComparison_section, rootComparison_section, Category.assoc]
  rw [op_comp, Functor.map_comp, Category.assoc]
  exact congrArg (_ ≫ ·) ((toSheafify Scheme.etaleTopology (rootsPresheaf m)).naturality f.op).symm

variable [IsAlgClosed k] [CharZero k]

theorem rootComparison_isIso (a : Y ⟶ Spec (.of k)) {m : ℕ} (hm : 0 < m) :
    IsIso (rootComparison a m) := by
  have := rootConstants_isIso a hm
  unfold rootComparison
  infer_instance

theorem restrictionPull_mu (a : Y ⟶ Spec (.of k)) (f : X ⟶ Y) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    IsIso ((restrictionPull f).app (mu ℓ n)) := by
  have hm := pow_pos (Fact.out : ℓ.Prime).pos n
  have := rootComparison_isIso a hm
  have h := rootComparison_isIso (f ≫ a) hm
  rw [← rootComparison_pull, ← Category.assoc] at h
  unfold mu
  exact IsIso.of_isIso_comp_left
    ((constantPull f (rootGroup k (ℓ ^ n))).hom ≫ (inverseImage f).map (rootComparison a (ℓ ^ n))) _

end HodgeConjecture.EtaleCohomology
