module

public import HodgeConjecture.Realization.Etale.KummerLift
public import HodgeConjecture.Realization.Etale.KummerRestriction
public import HodgeConjecture.Realization.Etale.TorsionTower
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# The integral and rational Kummer obstruction

At degree two the obstruction takes values in the Tate module of H²
of the units. Compatible lifts give surjectivity over any complex scheme.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleTate

open AlgebraicGeometry CategoryTheory EtaleCohomology EtaleAdic
open scoped TensorProduct

variable (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{0})

def obstructionAt (n : ℕ) :
    (tower ℓ 2 X).obj n →+ torsionAt ℓ (H bigUnits 2 X) n where
  toFun x := ⟨kummerObstruction ℓ n X x, by
    change (ℓ ^ n : ℕ) • kummerObstruction ℓ n X x = 0
    rw [← map_nsmul, (tower ℓ 2 X).killed, map_zero]⟩
  map_zero' := Subtype.ext (map_zero (kummerObstruction ℓ n X))
  map_add' x y := Subtype.ext (map_add (kummerObstruction ℓ n X) x y)

def integralObstruction : integral ℓ 2 X →ₗ[ℤ_[ℓ]] Tate ℓ (H bigUnits 2 X) :=
  Tower.map (A := tower ℓ 2 X) (B := torsionTower ℓ (H bigUnits 2 X))
    (fun n ↦ AddCommGrpCat.ofHom (obstructionAt ℓ X n)) (by
      intro n
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro x
      exact Subtype.ext (kummerObstruction_step ℓ n X x).symm)

theorem integralObstruction_entry (x : integral ℓ 2 X) (n : ℕ) :
    (integralObstruction ℓ X x).entry n = kummerObstruction ℓ n X (x.val n) := rfl

def rationalObstruction : rational ℓ 2 X →ₗ[ℚ_[ℓ]] rationalTate ℓ (H bigUnits 2 X) :=
  (integralObstruction ℓ X).baseChange ℚ_[ℓ]

theorem rationalObstruction_tmul (a : ℚ_[ℓ]) (x : integral ℓ 2 X) :
    rationalObstruction ℓ X (a ⊗ₜ[ℤ_[ℓ]] x) = a ⊗ₜ[ℤ_[ℓ]] integralObstruction ℓ X x :=
  LinearMap.baseChange_tmul (integralObstruction ℓ X) a x

variable {X} {Y : Scheme.{0}}

theorem integralObstruction_surjective (p : X ⟶ Spec (.of ℂ)) :
    Function.Surjective (integralObstruction ℓ X) := by
  intro z
  obtain ⟨x, hx⟩ := lift_kummerObstruction p ℓ z.entry z.entry_zero z.step
  exact ⟨x, Tate.ext hx⟩

theorem rationalObstruction_surjective (p : X ⟶ Spec (.of ℂ)) :
    Function.Surjective (rationalObstruction ℓ X) :=
  LinearMap.baseChange_surjective _ (integralObstruction_surjective ℓ p)

def integralTatePull (f : X ⟶ Y) :
    Tate ℓ (H bigUnits 2 Y) →ₗ[ℤ_[ℓ]] Tate ℓ (H bigUnits 2 X) :=
  Tate.map (((cohomology 2).obj bigUnits).map f.op)

def rationalTatePull (f : X ⟶ Y) :
    rationalTate ℓ (H bigUnits 2 Y) →ₗ[ℚ_[ℓ]] rationalTate ℓ (H bigUnits 2 X) :=
  (integralTatePull ℓ f).baseChange ℚ_[ℓ]

theorem integralObstruction_natural (f : X ⟶ Y) (x : integral ℓ 2 Y) :
    integralObstruction ℓ X (integralPull ℓ 2 f x) =
      integralTatePull ℓ f (integralObstruction ℓ Y x) :=
  Tate.ext fun n ↦ kummerObstruction_natural ℓ n f (x.val n)

theorem rationalObstruction_natural (f : X ⟶ Y) (x : rational ℓ 2 Y) :
    rationalObstruction ℓ X (pull ℓ 2 f x) =
      rationalTatePull ℓ f (rationalObstruction ℓ Y x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    rw [pull, LinearMap.baseChange_tmul, rationalObstruction_tmul, rationalObstruction_tmul,
      integralObstruction_natural, rationalTatePull, LinearMap.baseChange_tmul]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end HodgeConjecture.EtaleTate
