module

public import HodgeConjecture.Realization.ProjectiveLineTransitionComparison

/-!
# Scalar extensions of the projective-line transition group

The common coordinate is the exponent of the Laurent transition. Complex
scalars recover scheme de Rham H². With ℓ-adic coefficients the image is
exactly the span of the rational Kummer class.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ProjectiveLineTransition

open ProjectiveLineDeRham EtaleLine EtaleRuling EtaleTate TensorProduct

/-- Extend the integral degree coordinate to any coefficient field. -/
def coeff (K : Type*) [Field K] : (K ⊗[ℤ] TransitionPicard ℂ) ≃ₗ[K] K :=
  (LinearEquiv.baseChange ℤ K _ _ powers.symm.toIntLinearEquiv).trans
    (AlgebraTensorModule.rid ℤ K K)

theorem coeff_tmul (K : Type*) [Field K] (a : K) (x : TransitionPicard ℂ) :
    coeff K (a ⊗ₜ[ℤ] x) = a * (powers.symm x : K) := by
  change (powers.symm x) • a = _
  rw [zsmul_eq_mul, mul_comm]

theorem coeff_generator (K : Type*) [Field K] (a : K) :
    coeff K (a ⊗ₜ[ℤ] generator) = a := by
  have h : powers 1 = generator := by rw [powers_apply, one_zsmul]
  rw [coeff_tmul, ← h, AddEquiv.symm_apply_apply, Int.cast_one, mul_one]

/-- Extension of the scheme Chern map to complex scalars. -/
def schemeExtension : (ℂ ⊗[ℤ] TransitionPicard ℂ) ≃ₗ[ℂ] SchemeH2 ℂ :=
  (coeff ℂ).trans (schemeResidueEquiv ℂ).symm

theorem schemeExtension_tmul (a : ℂ) (x : TransitionPicard ℂ) :
    schemeExtension (a ⊗ₜ[ℤ] x) = a • schemeChern x := by
  apply (schemeResidueEquiv ℂ).injective
  rw [schemeExtension, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    coeff_tmul, map_smul, schemeChern_residue, smul_eq_mul]

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Extension to ℚℓ of the compatible Kummer family. -/
def etaleExtension : (ℚ_[ℓ] ⊗[ℤ] TransitionPicard ℂ) →ₗ[ℚ_[ℓ]] rational ℓ 2 line :=
  (LinearMap.toSpanSingleton _ _ (rationalHyperplane ℓ)).comp (coeff ℚ_[ℓ]).toLinearMap

theorem etaleExtension_apply (z : ℚ_[ℓ] ⊗[ℤ] TransitionPicard ℂ) :
    etaleExtension ℓ z = coeff ℚ_[ℓ] z • rationalHyperplane ℓ := rfl

theorem etaleExtension_tmul (a : ℚ_[ℓ]) (x : TransitionPicard ℂ) :
    etaleExtension ℓ (a ⊗ₜ[ℤ] x) = a ⊗ₜ[ℤ_[ℓ]] etaleChern ℓ x := by
  obtain ⟨j, rfl⟩ := powers.surjective x
  rw [etaleExtension_apply, coeff_tmul, AddEquiv.symm_apply_apply, etaleChern_powers,
    mul_comm, mul_smul, Int.cast_smul_eq_zsmul, rationalHyperplane,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact (map_zsmul (TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] (integral ℓ 2 line) a) j
    (integralHyperplane ℓ)).symm

theorem etaleExtension_injective : Function.Injective (etaleExtension ℓ) :=
  (LinearMap.ker_eq_bot.mp (LinearMap.ker_toSpanSingleton ℚ_[ℓ]
    (rationalHyperplane_ne_zero ℓ))).comp (coeff ℚ_[ℓ]).injective

theorem etaleExtension_range :
    LinearMap.range (etaleExtension ℓ) = Submodule.span ℚ_[ℓ] {rationalHyperplane ℓ} := by
  rw [etaleExtension, LinearMap.range_comp_of_range_eq_top _ (coeff ℚ_[ℓ]).range,
    LinearMap.range_toSpanSingleton]

end HodgeConjecture.ProjectiveLineTransition
