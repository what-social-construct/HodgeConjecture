module

public import HodgeConjecture.Realization.Etale.AdicLimit
public import HodgeConjecture.Realization.Etale.BigCohomology
public import HodgeConjecture.Realization.Etale.TateTower
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Rational étale cohomology with one Tate twist

At each stage use Ext over the big étale site with coefficients μ_(ℓ^n).
Take compatible families before extending scalars to ℚ_[ℓ]. All pullbacks
come from the maps on the free sheaves of the represented schemes.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleTate

open AlgebraicGeometry CategoryTheory Opposite EtaleCohomology EtaleAdic
open scoped TensorProduct

variable (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) {X Y Z : Scheme.{0}}

/-- The constant zero-th stage μ₁ is harmless in this indexing. -/
def tower (X : Scheme.{0}) : Tower ℓ where
  obj n := H (mu ℓ n) i X
  step n := ((cohomology i).map (transition ℓ n)).app (op X)
  killed n := killed (mu_killed ℓ n) i X

/-- The pullback on the finite-level torsion group. -/
def stage (f : X ⟶ Y) (n : ℕ) : (tower ℓ i Y).obj n ⟶ (tower ℓ i X).obj n :=
  ((cohomology i).obj (mu ℓ n)).map f.op

theorem natural (f : X ⟶ Y) (n : ℕ) :
    stage ℓ i f (n + 1) ≫ (tower ℓ i X).step n =
      (tower ℓ i Y).step n ≫ stage ℓ i f n :=
  ((cohomology i).map (transition ℓ n)).naturality f.op

theorem stage_id (n : ℕ) :
    stage ℓ i (𝟙 X) n = 𝟙 _ :=
  ((cohomology i).obj (mu ℓ n)).map_id _

theorem stage_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    stage ℓ i (f ≫ g) n = stage ℓ i g n ≫ stage ℓ i f n :=
  ((cohomology i).obj (mu ℓ n)).map_comp _ _

abbrev integral (X : Scheme.{0}) := (tower ℓ i X).limit

def integralPull (f : X ⟶ Y) : integral ℓ i Y →ₗ[ℤ_[ℓ]] integral ℓ i X :=
  Tower.map (A := tower ℓ i Y) (B := tower ℓ i X) (stage ℓ i f) (natural ℓ i f)

theorem integralPull_id : integralPull ℓ i (𝟙 X) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext n
  change stage ℓ i (𝟙 X) n (x.val n) = x.val n
  rw [stage_id]
  rfl

theorem integralPull_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    integralPull ℓ i (f ≫ g) = (integralPull ℓ i f).comp (integralPull ℓ i g) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext n
  change stage ℓ i (f ≫ g) n (x.val n) = stage ℓ i f n (stage ℓ i g n (x.val n))
  rw [stage_comp]
  rfl

/-- The rational inverse-limit realization, with a single Tate twist. -/
abbrev rational (X : Scheme.{0}) := ℚ_[ℓ] ⊗[ℤ_[ℓ]] integral ℓ i X

/-- Contravariant pullback on the rational groups. -/
def pull (f : X ⟶ Y) : rational ℓ i Y →ₗ[ℚ_[ℓ]] rational ℓ i X :=
  (integralPull ℓ i f).baseChange ℚ_[ℓ]

@[simp]
theorem pull_id : pull ℓ i (𝟙 X) = LinearMap.id := by
  rw [pull, integralPull_id, LinearMap.baseChange_id]

theorem pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pull ℓ i (f ≫ g) = (pull ℓ i f).comp (pull ℓ i g) := by
  rw [pull, integralPull_comp, LinearMap.baseChange_comp]
  rfl

theorem pull_pull (f : X ⟶ Y) (g : Y ⟶ Z) (x : rational ℓ i Z) :
    pull ℓ i f (pull ℓ i g x) = pull ℓ i (f ≫ g) x :=
  (LinearMap.congr_fun (pull_comp ℓ i f g) x).symm

end HodgeConjecture.EtaleTate
