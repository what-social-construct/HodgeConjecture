module

public import HodgeConjecture.Realization.Etale.AdicOrder
public import HodgeConjecture.Realization.Etale.AffineUnitVanishing
public import HodgeConjecture.Realization.Etale.KummerClass
public import HodgeConjecture.Realization.Etale.LineClutch

/-!
# The Kummer hyperplane on the projective line

We take the first Chern class of the Laurent coordinate glued on the two
standard charts. Vanishing of H¹ of the chart units gives exact order
at every level. The class survives extension of scalars unconditionally.
An order bound on the line groups suffices for generation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.EtaleLine

open AlgebraicGeometry EtaleCohomology EtaleTate
open scoped TensorProduct

attribute [local instance] grothendieck

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Integral Kummer class with the sign convention fixed by `hyperplane`. -/
def integralHyperplane : integral ℓ 2 (projectiveLine ℂ) :=
  firstChern (projectiveLineStructureMorphism ℂ).1 ℓ hyperplane

/-- The normalized class in H² of the projective line with coefficients ℚ_ℓ(1). -/
def rationalHyperplane : rational ℓ 2 (projectiveLine ℂ) :=
  (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] integralHyperplane ℓ

/-- Exact order, including the trivial level n = 0. -/
theorem hyperplane_order (n k : ℕ) :
    k • (integralHyperplane ℓ).val n = 0 ↔ ℓ ^ n ∣ k := by
  rw [integralHyperplane, firstChern_apply, ← map_nsmul, kummer_zero_iff]
  constructor
  · rintro ⟨z, hz⟩
    exact dvd_of_nsmul_hyperplane (ℓ ^ n) k (fun _ _ ↦ chart_subsingleton.elim _ _) z hz
  · rintro ⟨m, rfl⟩
    exact ⟨m • hyperplane, (mul_smul (ℓ ^ n) m hyperplane).symm⟩

theorem rationalHyperplane_ne_zero : rationalHyperplane ℓ ≠ 0 :=
  EtaleAdic.Tower.one_tmul_ne_zero (integralHyperplane ℓ) (hyperplane_order ℓ)

/-- The matching upper bound on the line groups. -/
def LineBound : Prop :=
  ∀ n, Finite ((tower ℓ 2 (projectiveLine ℂ)).obj n) ∧
    Nat.card ((tower ℓ 2 (projectiveLine ℂ)).obj n) ≤ ℓ ^ n

/-- Given the upper bound, multiples of the Kummer class give all coordinates. -/
def coordinates (h : LineBound ℓ) : EtaleAdic.Tower.Coordinates (tower ℓ 2 (projectiveLine ℂ)) :=
  EtaleAdic.Tower.coordinatesOfOrder (integralHyperplane ℓ) (hyperplane_order ℓ) h

theorem coordinates_apply (h : LineBound ℓ) (n : ℕ) :
    (coordinates ℓ h).coord n ((integralHyperplane ℓ).val n) = 1 :=
  EtaleAdic.Tower.coordinatesOfOrder_apply (integralHyperplane ℓ) (hyperplane_order ℓ) h n

theorem coordinates_symm_one (h : LineBound ℓ) :
    (coordinates ℓ h).rationalEquiv.symm 1 = rationalHyperplane ℓ :=
  (coordinates ℓ h).rationalEquiv_symm_one (integralHyperplane ℓ) (coordinates_apply ℓ h)

end HodgeConjecture.EtaleLine
