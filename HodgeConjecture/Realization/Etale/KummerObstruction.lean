module

public import HodgeConjecture.Realization.Etale.KummerClass

/-!
# The Kummer obstruction on a complex scheme

The image of the map out of H²(μ_{ℓ^n}) is exactly the ℓ^n-torsion
in H² of the units. Its kernel consists of the finite-level Chern
classes. One degree lower, global units produce H¹(μ_{ℓ^n}) when H¹
of the units vanishes.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleTate

open AlgebraicGeometry CategoryTheory Opposite EtaleCohomology

attribute [local instance] smallGrothendieck grothendieck

variable {X : Scheme.{0}} (p : X ⟶ Spec (.of ℂ)) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)

private theorem map_power (m i : ℕ) (x : Sheaf.H.{1} (smallUnits X) i) :
    Sheaf.H.map (kummerSequence X m).g i x = m • x := by
  let L := Abelian.extFunctorObj.{1} (smallZ X) i
  have hp : L.map (kummerSequence X m).g = m • 𝟙 (L.obj (smallUnits X)) := by
    erw [kummerSequence_g, Functor.map_nsmul, L.map_id]
    rfl
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hp) x

/-- Comparison for H² of the units, with the same convention as `unitsEquiv`. -/
def unitsEquiv₂ (X : Scheme.{0}) :
    H bigUnits 2 X ≃+ Sheaf.H.{1} (smallUnits X) 2 :=
  (bigSmall X bigUnits 2).trans (changeCoefficients 2 X (restrictUnitsIso X))

/-- The next arrow after the Kummer boundary in degree two. -/
def kummerObstruction (X : Scheme.{0}) :
    (tower ℓ 2 X).obj n →+ H bigUnits 2 X :=
  (unitsEquiv₂ X).symm.toAddMonoidHom.comp
    ((Sheaf.H.map (kummerSequence X (ℓ ^ n)).f 2).comp (stageEquiv ℓ 2 X n).toAddMonoidHom)

theorem unitsEquiv₂_obstruction (x : (tower ℓ 2 X).obj n) :
    unitsEquiv₂ X (kummerObstruction ℓ n X x) =
      Sheaf.H.map (kummerSequence X (ℓ ^ n)).f 2 (stageEquiv ℓ 2 X n x) :=
  (unitsEquiv₂ X).apply_symm_apply _

theorem kummerObstruction_zero_iff (x : (tower ℓ 2 X).obj n) :
    kummerObstruction ℓ n X x = 0 ↔ ∃ y, kummer p ℓ n y = x := by
  let h := kummerSequence_exact p (ℓ ^ n) (pow_pos (Fact.out : ℓ.Prime).pos n)
  rw [← (unitsEquiv₂ X).injective.eq_iff, map_zero, unitsEquiv₂_obstruction]
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := Sheaf.H.longSequence_exact₁ h _ hx (n₀ := 1) rfl
    refine ⟨(unitsEquiv X).symm a, (stageEquiv ℓ 2 X n).injective ?_⟩
    rw [stage_kummer, AddEquiv.apply_symm_apply]
    exact ha
  · rintro ⟨y, rfl⟩
    rw [stage_kummer]
    have hz : AddCommGrpCat.ofHom (boundary p ℓ n) ≫
        AddCommGrpCat.ofHom (Sheaf.H.map (kummerSequence X (ℓ ^ n)).f 2) = 0 :=
      (Sheaf.H.longSequence_exact h 1 2 rfl).zero 2
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hz) (unitsEquiv X y)

include p in
theorem exists_kummerObstruction_iff (z : H bigUnits 2 X) :
    (∃ x, kummerObstruction ℓ n X x = z) ↔ (ℓ ^ n : ℕ) • z = 0 := by
  let h := kummerSequence_exact p (ℓ ^ n) (pow_pos (Fact.out : ℓ.Prime).pos n)
  rw [← (unitsEquiv₂ X).injective.eq_iff (a := (ℓ ^ n : ℕ) • z), map_nsmul, map_zero]
  erw [← map_power]
  constructor
  · rintro ⟨x, rfl⟩
    rw [unitsEquiv₂_obstruction]
    have hz : AddCommGrpCat.ofHom (Sheaf.H.map (kummerSequence X (ℓ ^ n)).f 2) ≫
        AddCommGrpCat.ofHom (Sheaf.H.map (kummerSequence X (ℓ ^ n)).g 2) = 0 :=
      (Sheaf.H.longSequence_exact h 1 2 rfl).zero 3
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hz) (stageEquiv ℓ 2 X n x)
  · intro hz
    obtain ⟨a, ha⟩ := Sheaf.H.longSequence_exact₂ h _ hz
    refine ⟨(stageEquiv ℓ 2 X n).symm a, (unitsEquiv₂ X).injective ?_⟩
    rw [unitsEquiv₂_obstruction, AddEquiv.apply_symm_apply]
    exact ha

theorem kummer_surjective_iff :
    Function.Surjective (kummer p ℓ n) ↔ ∀ z : H bigUnits 2 X, (ℓ ^ n : ℕ) • z = 0 → z = 0 := by
  constructor
  · intro hs z hz
    obtain ⟨x, rfl⟩ := (exists_kummerObstruction_iff p ℓ n z).mpr hz
    exact (kummerObstruction_zero_iff p ℓ n x).mpr (hs x)
  · intro hz x
    apply (kummerObstruction_zero_iff p ℓ n x).mp
    exact hz _ ((exists_kummerObstruction_iff p ℓ n _).mp ⟨x, rfl⟩)

/-- Global sections identify with H⁰ of the small-site units. -/
def unitsEquiv₀ (X : Scheme.{0}) :
    bigUnits.obj.obj (op X) ≃+ Sheaf.H.{1} (smallUnits X) 0 :=
  (Sheaf.H.equiv₀ ((restrictSmall X).obj bigUnits)
    (MorphismProperty.Over.mkIdTerminal (@Etale) X)).symm.trans
      (changeCoefficients 0 X (restrictUnitsIso X))

def unitsBoundary : Sheaf.H.{1} (smallUnits X) 0 →+ smallH ℓ 1 X n :=
  Sheaf.H.δ (kummerSequence_exact p (ℓ ^ n) (pow_pos (Fact.out : ℓ.Prime).pos n)) 0 1 rfl

/-- Kummer boundary of a global unit. -/
def kummerUnits : bigUnits.obj.obj (op X) →+ H (mu ℓ n) 1 X :=
  (stageEquiv ℓ 1 X n).symm.toAddMonoidHom.comp
    ((unitsBoundary p ℓ n).comp (unitsEquiv₀ X).toAddMonoidHom)

theorem stage_kummerUnits (x : bigUnits.obj.obj (op X)) :
    stageEquiv ℓ 1 X n (kummerUnits p ℓ n x) = unitsBoundary p ℓ n (unitsEquiv₀ X x) :=
  (stageEquiv ℓ 1 X n).apply_symm_apply _

theorem kummerUnits_surjective (h : Subsingleton (H bigUnits 1 X)) :
    Function.Surjective (kummerUnits p ℓ n) := by
  intro x
  let hs := kummerSequence_exact p (ℓ ^ n) (pow_pos (Fact.out : ℓ.Prime).pos n)
  have hz : Sheaf.H.map (kummerSequence X (ℓ ^ n)).f 1 (stageEquiv ℓ 1 X n x) = 0 :=
    ((unitsEquiv X).surjective.subsingleton).elim _ _
  obtain ⟨a, ha⟩ := Sheaf.H.longSequence_exact₁ hs _ hz (n₀ := 0) rfl
  refine ⟨(unitsEquiv₀ X).symm a, (stageEquiv ℓ 1 X n).injective ?_⟩
  rw [stage_kummerUnits, AddEquiv.apply_symm_apply]
  exact ha

theorem kummerUnits_zero_iff (x : bigUnits.obj.obj (op X)) :
    kummerUnits p ℓ n x = 0 ↔ ∃ y, (ℓ ^ n : ℕ) • y = x := by
  let h := kummerSequence_exact p (ℓ ^ n) (pow_pos (Fact.out : ℓ.Prime).pos n)
  rw [← (stageEquiv ℓ 1 X n).injective.eq_iff, map_zero, stage_kummerUnits]
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := Sheaf.H.longSequence_exact₃ h _ rfl hx
    refine ⟨(unitsEquiv₀ X).symm a, (unitsEquiv₀ X).injective ?_⟩
    rw [map_nsmul, AddEquiv.apply_symm_apply]
    exact (map_power _ _ _).symm.trans ha
  · rintro ⟨y, rfl⟩
    rw [map_nsmul]
    erw [← map_power]
    have hz : AddCommGrpCat.ofHom (Sheaf.H.map (kummerSequence X (ℓ ^ n)).g 0) ≫
        AddCommGrpCat.ofHom (unitsBoundary p ℓ n) = 0 := (Sheaf.H.longSequence_exact h 0 1 rfl).zero 1
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hz) (unitsEquiv₀ X y)

end HodgeConjecture.EtaleTate
