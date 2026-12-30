module

public import HodgeConjecture.Realization.Etale.KummerSequence
public import HodgeConjecture.Realization.Etale.TowerComparison
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences

/-!
# Kummer classes and the coefficient transitions

Taking the boundary of a single class in H¹ of the units at all levels
defines its integral Tate class. Its reduction vanishes precisely when
that original class is divisible by the exponent.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleTate

open AlgebraicGeometry CategoryTheory Opposite EtaleCohomology

attribute [local instance] smallGrothendieck grothendieck

variable {X : Scheme.{0}} (p : X ⟶ Spec (.of ℂ)) (ℓ : ℕ) [Fact ℓ.Prime]

/-- H¹ of the units is evaluated by the same site comparison as the target. -/
def unitsEquiv (X : Scheme.{0}) :
    H bigUnits 1 X ≃+ Sheaf.H.{1} (smallUnits X) 1 :=
  (bigSmall X bigUnits 1).trans (changeCoefficients 1 X (restrictUnitsIso X))

def boundary (n : ℕ) : Sheaf.H.{1} (smallUnits X) 1 →+ smallH ℓ 2 X n :=
  Sheaf.H.δ (kummerSequence_exact p (ℓ ^ n) (pow_pos (Fact.out : ℓ.Prime).pos n)) 1 2 rfl

theorem boundary_step (n : ℕ) (x : Sheaf.H.{1} (smallUnits X) 1) :
    Sheaf.H.map (smallTransition ℓ n X) 2 (boundary p ℓ (n + 1) x) = boundary p ℓ n x := by
  have h := Sheaf.H.δ_naturality 1 2 rfl
    (kummerSequence_exact p (ℓ ^ (n + 1)) (pow_pos (Fact.out : ℓ.Prime).pos _))
    (kummerSequence_exact p (ℓ ^ n) (pow_pos (Fact.out : ℓ.Prime).pos _))
    (kummerStep X ℓ n) x
  change boundary p ℓ n (Sheaf.H.map (𝟙 (smallUnits X)) 1 x) =
    Sheaf.H.map (smallTransition ℓ n X) 2 (boundary p ℓ (n + 1) x) at h
  rw [Sheaf.H.map_id_apply] at h
  exact h.symm

theorem unitsPower_map (m : ℕ) (x : Sheaf.H.{1} (smallUnits X) 1) :
    Sheaf.H.map (kummerSequence X m).g 1 x = m • x := by
  erw [kummerSequence_g]
  change Sheaf.H.map (m • 𝟙 (smallUnits X)) 1 x = _
  induction m with
  | zero =>
    rw [zero_smul, zero_smul, Sheaf.H.map_apply, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]
  | succ m ih =>
    rw [succ_nsmul, Sheaf.H.map_add_apply, Sheaf.H.map_id_apply, ih, succ_nsmul]

theorem boundary_zero_iff (n : ℕ) (x : Sheaf.H.{1} (smallUnits X) 1) :
    boundary p ℓ n x = 0 ↔ ∃ y, (ℓ ^ n : ℕ) • y = x := by
  let h := kummerSequence_exact p (ℓ ^ n) (pow_pos (Fact.out : ℓ.Prime).pos n)
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := Sheaf.H.longSequence_exact₃ h x rfl hx
    exact ⟨y, (unitsPower_map _ _).symm.trans hy⟩
  · rintro ⟨y, rfl⟩
    erw [← unitsPower_map]
    have hz : AddCommGrpCat.ofHom (Sheaf.H.map (kummerSequence X (ℓ ^ n)).g 1) ≫
        AddCommGrpCat.ofHom (boundary p ℓ n) = 0 := (Sheaf.H.longSequence_exact h 1 2 rfl).zero 1
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hz) y

/-- The boundary with domain and codomain in the original big-site model. -/
def kummer (n : ℕ) : H bigUnits 1 X →+ (tower ℓ 2 X).obj n :=
  (stageEquiv ℓ 2 X n).symm.toAddMonoidHom.comp
    ((boundary p ℓ n).comp (unitsEquiv X).toAddMonoidHom)

theorem stage_kummer (n : ℕ) (x : H bigUnits 1 X) :
    stageEquiv ℓ 2 X n (kummer p ℓ n x) = boundary p ℓ n (unitsEquiv X x) :=
  (stageEquiv ℓ 2 X n).apply_symm_apply _

theorem kummer_step (n : ℕ) (x : H bigUnits 1 X) :
    (tower ℓ 2 X).step n (kummer p ℓ (n + 1) x) = kummer p ℓ n x := by
  apply (stageEquiv ℓ 2 X n).injective
  rw [stageEquiv_step, stage_kummer, stage_kummer, boundary_step]

theorem kummer_zero_iff (n : ℕ) (x : H bigUnits 1 X) :
    kummer p ℓ n x = 0 ↔ ∃ y, (ℓ ^ n : ℕ) • y = x := by
  rw [← (stageEquiv ℓ 2 X n).injective.eq_iff, map_zero, stage_kummer, boundary_zero_iff]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(unitsEquiv X).symm y, (unitsEquiv X).injective ?_⟩
    rw [map_nsmul, AddEquiv.apply_symm_apply, hy]
  · rintro ⟨y, rfl⟩
    exact ⟨unitsEquiv X y, (map_nsmul _ _ _).symm⟩

/-- The integral first Chern class of a class of transition functions. -/
def firstChern : H bigUnits 1 X →+ integral ℓ 2 X where
  toFun x := ⟨fun n ↦ kummer p ℓ n x, fun n ↦ kummer_step p ℓ n x⟩
  map_zero' := Subtype.ext (funext fun n ↦ map_zero (kummer p ℓ n))
  map_add' x y := Subtype.ext (funext fun n ↦ map_add (kummer p ℓ n) x y)

theorem firstChern_apply (x : H bigUnits 1 X) (n : ℕ) :
    (firstChern p ℓ x).val n = kummer p ℓ n x := rfl

end HodgeConjecture.EtaleTate
