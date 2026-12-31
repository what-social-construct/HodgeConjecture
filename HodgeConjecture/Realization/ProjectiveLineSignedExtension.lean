module

public import HodgeConjecture.Realization.ProjectiveLineTransitionScalars
public import HodgeConjecture.Realization.Etale.ChartBaseChange
public import HodgeConjecture.Realization.Etale.CoefficientDescent
public import HodgeConjecture.LinearAlgebra.PadicQuadratic

/-!
# The signed transition after extending coefficients

Extend the same integer transition coordinate along ℤ → ℚ_ℓ → N.
The resulting map is an isomorphism onto the simultaneous kernel of
the geometric diagonal and chart restrictions over N.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ProjectiveLineTransition

open QuadricEtale EtaleRuling EtaleTate ProjectiveLineDeRham
open scoped TensorProduct

variable (ℓ : ℕ) [Fact ℓ.Prime] (N : Type*) [Field N] [Algebra ℚ_[ℓ] N]

/-- The transition with scalar one gives the second ruling minus the first. -/
def signedExtension : (N ⊗[ℤ] TransitionPicard ℂ) →ₗ[N] (N ⊗[ℚ_[ℓ]] Surface ℓ) :=
  (LinearMap.toSpanSingleton N _ ((1 : N) ⊗ₜ[ℚ_[ℓ]] normalizedCycle ℓ)).comp
    (coeff N).toLinearMap

theorem signedExtension_apply (x : N ⊗[ℤ] TransitionPicard ℂ) :
    signedExtension ℓ N x = coeff N x ⊗ₜ[ℚ_[ℓ]] normalizedCycle ℓ := by
  change coeff N x • ((1 : N) ⊗ₜ[ℚ_[ℓ]] normalizedCycle ℓ) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem signedExtension_generator (a : N) :
    signedExtension ℓ N (a ⊗ₜ[ℤ] generator) = a ⊗ₜ[ℚ_[ℓ]] normalizedCycle ℓ := by
  rw [signedExtension_apply, coeff_generator]

/-- Compatibility with the original rational Kummer realization followed
by the signed pullback. -/
theorem signedExtension_tmul (a : N) (x : TransitionPicard ℂ) :
    signedExtension ℓ N (a ⊗ₜ[ℤ] x) =
      a ⊗ₜ[ℚ_[ℓ]] aVanishingCycle ℓ (etaleExtension ℓ (1 ⊗ₜ[ℤ] x)) := by
  rw [signedExtension_apply, coeff_tmul, etaleExtension_apply, coeff_tmul, one_mul,
    map_smul, ← TensorProduct.smul_tmul, Algebra.smul_def, map_intCast, mul_comm]
  rfl

theorem signedExtension_injective : Function.Injective (signedExtension ℓ N) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro t ht
  apply (coeff N).injective
  rw [map_zero]
  by_contra h
  rw [signedExtension_apply] at ht
  exact normalizedCycle_ne_zero ℓ ((tmul_eq_zero_iff_of_ne_zero h _).mp ht)

theorem signedExtension_range :
    LinearMap.range (signedExtension ℓ N) =
      Submodule.span N {(1 : N) ⊗ₜ[ℚ_[ℓ]] normalizedCycle ℓ} := by
  rw [signedExtension, LinearMap.range_comp_of_range_eq_top _ (coeff N).range,
    LinearMap.range_toSpanSingleton]

theorem signedExtension_iff (x : N ⊗[ℚ_[ℓ]] Surface ℓ) :
    (∃! t, signedExtension ℓ N t = x) ↔
      (QuadricEtale.restrict ℓ).baseChange N x = 0 ∧
      ∀ i j, (pull ℓ 2 (corner i j)).baseChange N x = 0 := by
  rw [rational_signed_baseChange, ← signedExtension_range]
  exact ⟨fun h ↦ h.exists, fun ⟨t, ht⟩ ↦
    ⟨t, ht, fun _ h ↦ signedExtension_injective ℓ N (h.trans ht.symm)⟩⟩

theorem signedExtension_full_iff :
    LinearMap.range (signedExtension ℓ N) =
      LinearMap.ker ((QuadricEtale.restrict ℓ).baseChange N) ↔ RationalCorner ℓ := by
  rw [signedExtension_range, eq_comm, kernel_baseChange_iff_rationalCorner]

open PadicQuadratic GaloisDescent

/-- Give the transition of degree one the coefficient √ℓ. -/
def quadraticCycle : Coefficients ℓ ⊗[ℚ_[ℓ]] Surface ℓ :=
  signedExtension ℓ (Coefficients ℓ) (omega ℓ ⊗ₜ[ℤ] generator)

theorem quadraticCycle_ne_zero : quadraticCycle ℓ ≠ 0 := by
  rw [quadraticCycle, signedExtension_generator,
    Ne, tmul_eq_zero_iff_of_ne_zero (omega_ne_zero ℓ)]
  exact normalizedCycle_ne_zero ℓ

theorem quadraticCycle_signs :
    (QuadricEtale.swap ℓ).baseChange (Coefficients ℓ) (quadraticCycle ℓ) = -quadraticCycle ℓ ∧
    scalarAction (conjugation ℓ) (quadraticCycle ℓ) = -quadraticCycle ℓ := by
  rw [quadraticCycle, signedExtension_generator]
  constructor
  · rw [LinearMap.baseChange_tmul, (normalizedCycle_properties ℓ).2.1, TensorProduct.tmul_neg]
  · rw [scalarAction_tmul, conjugation_omega, TensorProduct.neg_tmul]

/-- The combined operation fixes a nonzero class which does not descend
as an individual coefficient tensor. -/
theorem quadraticCycle_fixed_not_descended :
    scalarAction (conjugation ℓ)
      ((QuadricEtale.swap ℓ).baseChange (Coefficients ℓ) (quadraticCycle ℓ)) = quadraticCycle ℓ ∧
    quadraticCycle ℓ ∉ Set.range
      (tensorInclude (K := ℚ_[ℓ]) (N := Coefficients ℓ) (V := Surface ℓ)) := by
  obtain ⟨hs, hc⟩ := quadraticCycle_signs ℓ
  refine ⟨by rw [hs, map_neg, hc, neg_neg], ?_⟩
  intro hx
  have e := ((mem_range_tensorInclude_iff_fixed _).mp hx (conjugation ℓ)).symm.trans hc
  rw [← add_eq_zero_iff_eq_neg, ← two_smul ℚ_[ℓ], smul_eq_zero,
    or_iff_right two_ne_zero] at e
  exact quadraticCycle_ne_zero ℓ e

end HodgeConjecture.ProjectiveLineTransition
