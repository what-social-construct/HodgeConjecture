module

public import HodgeConjecture.Realization.Etale.KummerObstruction

/-!
# Compatible lifts of Kummer obstructions

The transition on the obstruction in H² of the units is multiplication
by ℓ. Every compatible sequence starting at zero lifts to an integral
Tate class. At each step a Kummer boundary corrects the discrepancy
with the lift already chosen at the preceding level.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleTate

open AlgebraicGeometry CategoryTheory EtaleCohomology

attribute [local instance] smallGrothendieck grothendieck

/-- The Kummer obstruction intertwines the Tate transition with multiplication by ℓ. -/
theorem kummerObstruction_step (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (X : Scheme.{0})
    (x : (tower ℓ 2 X).obj (n + 1)) :
    kummerObstruction ℓ n X ((tower ℓ 2 X).step n x) =
      ℓ • kummerObstruction ℓ (n + 1) X x := by
  let f (m : ℕ) : smallMu ℓ m X ⟶ smallUnits X := (kummerSequence X (ℓ ^ m)).f
  have hs : smallTransition ℓ n X ≫ f n = f (n + 1) ≫ (ℓ • 𝟙 (smallUnits X)) := by
    rw [← kummerSequence_g]
    exact (kummerStep X ℓ n).comm₁₂
  apply (unitsEquiv₂ X).injective
  rw [map_nsmul, unitsEquiv₂_obstruction, unitsEquiv₂_obstruction, stageEquiv_step]
  let y := stageEquiv ℓ 2 X (n + 1) x
  change Sheaf.H.map (f n) 2 (Sheaf.H.map (smallTransition ℓ n X) 2 y) =
    ℓ • Sheaf.H.map (f (n + 1)) 2 y
  rw [← Sheaf.H.map_comp_apply, hs, Sheaf.H.map_comp_apply]
  let L := Abelian.extFunctorObj.{1} (smallZ X) 2
  have hp : L.map (ℓ • 𝟙 (smallUnits X)) = ℓ • 𝟙 (L.obj (smallUnits X)) := by
    rw [Functor.map_nsmul, L.map_id]
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hp) (Sheaf.H.map (f (n + 1)) 2 y)

/-- Lift a compatible sequence of torsion obstructions by successive
correction in the image of the Kummer boundary. -/
theorem lift_kummerObstruction {X : Scheme.{0}} (p : X ⟶ Spec (.of ℂ))
    (ℓ : ℕ) [Fact ℓ.Prime] (z : ℕ → H bigUnits 2 X) (hz : z 0 = 0)
    (hs : ∀ n, ℓ • z (n + 1) = z n) :
    ∃ x : integral ℓ 2 X, ∀ n, kummerObstruction ℓ n X (x.val n) = z n := by
  have killed (n : ℕ) : (ℓ ^ n : ℕ) • z n = 0 := by
    induction n with
    | zero => rw [hz, smul_zero]
    | succ n ih => rw [pow_succ, mul_smul, hs, ih]
  let F := fun n ↦ {x : (tower ℓ 2 X).obj n // kummerObstruction ℓ n X x = z n}
  have step (n : ℕ) (x : F n) : ∃ y : F (n + 1), (tower ℓ 2 X).step n y.val = x.val := by
    obtain ⟨y, hy⟩ := (exists_kummerObstruction_iff p ℓ (n + 1) (z (n + 1))).mpr (killed _)
    have he : kummerObstruction ℓ n X ((tower ℓ 2 X).step n y - x.val) = 0 := by
      rw [map_sub, kummerObstruction_step, hy, hs, x.property, sub_self]
    obtain ⟨a, ha⟩ := (kummerObstruction_zero_iff p ℓ n _).mp he
    refine ⟨⟨y - kummer p ℓ (n + 1) a, ?_⟩, ?_⟩
    · rw [map_sub, hy, (kummerObstruction_zero_iff p ℓ (n + 1) _).mpr ⟨a, rfl⟩, sub_zero]
    · change (tower ℓ 2 X).step n (y - kummer p ℓ (n + 1) a) = _
      rw [map_sub, kummer_step, ha, sub_sub_cancel]
  choose nextLift hnext using step
  let lift : ∀ n, F n :=
    Nat.rec (motive := F) ⟨0, (map_zero _).trans hz.symm⟩ nextLift
  exact ⟨⟨fun n ↦ (lift n).val, fun n ↦ hnext n (lift n)⟩, fun n ↦ (lift n).property⟩

end HodgeConjecture.EtaleTate
