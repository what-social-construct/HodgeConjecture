module

public import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# A quadratic coefficient field over the ℓ-adic numbers

The equation X² = ℓ has no solution in ℚ_[ℓ] by parity of the
valuation. Adjoining its root gives an explicit conjugation that
negates the root, including when ℓ = 2.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.PadicQuadratic

variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem no_square (x : ℚ_[ℓ]) : x ^ 2 ≠ (ℓ : ℚ_[ℓ]) := by
  intro h
  have hv := congrArg Padic.valuation h
  rw [Padic.valuation_pow, Padic.valuation_p, Nat.cast_ofNat] at hv
  omega

instance noRoot : Fact (∀ x : ℚ_[ℓ], x ^ 2 ≠ (ℓ : ℚ_[ℓ]) + 0 * x) :=
  ⟨fun x ↦ by simpa only [zero_mul, add_zero] using no_square ℓ x⟩

/-- The quadratic extension ℚ_[ℓ](√ℓ). -/
abbrev Coefficients := QuadraticAlgebra ℚ_[ℓ] (ℓ : ℚ_[ℓ]) 0

example : Field (Coefficients ℓ) := inferInstance
example : FiniteDimensional ℚ_[ℓ] (Coefficients ℓ) := inferInstance
example : IsGalois ℚ_[ℓ] (Coefficients ℓ) := inferInstance

theorem finrank_eq_two : Module.finrank ℚ_[ℓ] (Coefficients ℓ) = 2 :=
  QuadraticAlgebra.finrank_eq_two (ℓ : ℚ_[ℓ]) 0

def omega : Coefficients ℓ := QuadraticAlgebra.omega

theorem omega_sq :
    omega ℓ ^ 2 = algebraMap ℚ_[ℓ] (Coefficients ℓ) (ℓ : ℚ_[ℓ]) := by
  rw [omega, sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]

theorem omega_ne_zero : omega ℓ ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg QuadraticAlgebra.im h : (1 : ℚ_[ℓ]) = 0)

/-- The algebra automorphism induced by the other root. -/
def conjugation : Coefficients ℓ ≃ₐ[ℚ_[ℓ]] Coefficients ℓ :=
  { starRingAut (R := Coefficients ℓ) with
    commutes' := by
      intro x
      change star (algebraMap ℚ_[ℓ] (Coefficients ℓ) x) = _
      ext <;> simp }

theorem conjugation_omega : conjugation ℓ (omega ℓ) = -omega ℓ := by
  change star (omega ℓ) = _
  ext <;> simp [omega]

theorem conjugation_omega_ne : conjugation ℓ (omega ℓ) ≠ omega ℓ := by
  intro h
  have hi := congrArg QuadraticAlgebra.im h
  change (-1 : ℚ_[ℓ]) = 1 at hi
  norm_num at hi

end HodgeConjecture.PadicQuadratic
