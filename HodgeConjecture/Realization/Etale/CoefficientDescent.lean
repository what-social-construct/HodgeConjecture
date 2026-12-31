module

public import HodgeConjecture.LinearAlgebra.GaloisDescent
public import HodgeConjecture.Realization.Etale.RationalChartKernel

/-!
# Coefficient descent for the diagonal and chart restrictions

Coefficient automorphisms act on the left tensor factor. The geometric
restriction maps and the exchange of rulings act on the right.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleRuling

open QuadricEtale EtaleTate GaloisDescent
open scoped TensorProduct

section

variable {K N V : Type*} [Field K] [Field N] [Algebra K N]
    [AddCommGroup V] [Module K V]

theorem tmul_eq_zero_iff_of_ne_zero {a : N} (ha : a ≠ 0) (v : V) :
    a ⊗ₜ[K] v = 0 ↔ v = 0 := by
  have h : a ⊗ₜ[K] v = a • tensorInclude (N := N) (K := K) v := by
    rw [tensorInclude_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h, smul_eq_zero, or_iff_right ha]
  rw [← map_zero (tensorInclude (K := K) (N := N) (V := V)), tensorInclude_injective.eq_iff]

end

variable (ℓ : ℕ) [Fact ℓ.Prime] (N : Type*) [Field N] [Algebra ℚ_[ℓ] N]

/-- Over a finite Galois extension the fixed classes in the joint kernel
are exactly the original multiples, with a unique coefficient. -/
theorem fixed_signed_iff [FiniteDimensional ℚ_[ℓ] N] [IsGalois ℚ_[ℓ] N]
    (x : N ⊗[ℚ_[ℓ]] Surface ℓ) :
    ((∀ g : N ≃ₐ[ℚ_[ℓ]] N, scalarAction g x = x) ∧
      (QuadricEtale.restrict ℓ).baseChange N x = 0 ∧
      ∀ i j, (pull ℓ 2 (corner i j)).baseChange N x = 0) ↔
    ∃! c : ℚ_[ℓ], tensorInclude (N := N) (K := ℚ_[ℓ]) (c • normalizedCycle ℓ) = x := by
  constructor
  · rintro ⟨hfix, hd, hc⟩
    obtain ⟨z, rfl⟩ := (mem_range_tensorInclude_iff_fixed x).mpr hfix
    simp only [tensorInclude_apply, LinearMap.baseChange_tmul,
      tmul_eq_zero_iff_of_ne_zero one_ne_zero] at hd hc
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ((rational_signed_iff ℓ z).mp ⟨hd, hc⟩)
    exact ⟨c, rfl, fun _ h ↦ smul_left_injective _ (normalizedCycle_ne_zero ℓ)
      (tensorInclude_injective h)⟩
  · rintro ⟨c, rfl, _⟩
    refine ⟨fun g ↦ scalarAction_tensorInclude g _, ?_, ?_⟩
    · rw [tensorInclude_apply, LinearMap.baseChange_tmul, map_smul,
        (normalizedCycle_properties ℓ).1, smul_zero, TensorProduct.tmul_zero]
    · intro i j
      rw [tensorInclude_apply, LinearMap.baseChange_tmul, map_smul,
        normalizedCycle_chart, smul_zero, TensorProduct.tmul_zero]

/-- The rational criterion forces vanishing on every product chart,
even after extending coefficients. -/
theorem chart_zero_baseChange (h : RationalCorner ℓ) (i j : Bool) :
    (pull ℓ 2 (corner i j)).baseChange N = 0 := by
  have he : pull ℓ 2 (corner i j) = 0 :=
    LinearMap.ext fun z ↦ (rationalCorner_iff_all ℓ).mp h z i j
  rw [he, LinearMap.baseChange_zero]

/-- A nonzero anti-invariant scalar lets one run the first-chart test on
the anti-invariant part alone. No finiteness hypothesis on the field is needed. -/
theorem rationalCorner_iff_anti_test (g : N ≃ₐ[ℚ_[ℓ]] N)
    (a : N) (ha : a ≠ 0) (hg : g a = -a) :
    RationalCorner ℓ ↔ ∀ x : N ⊗[ℚ_[ℓ]] Surface ℓ,
      (QuadricEtale.restrict ℓ).baseChange N x = 0 → scalarAction g x = -x →
      (pull ℓ 2 j₀).baseChange N x = 0 := by
  constructor
  · intro h x _ _
    exact DFunLike.congr_fun (chart_zero_baseChange ℓ N h false false) x
  · intro h z hz
    have e := h (a ⊗ₜ[ℚ_[ℓ]] z)
      (by rw [LinearMap.baseChange_tmul, hz, TensorProduct.tmul_zero])
      (by rw [scalarAction_tmul, hg, TensorProduct.neg_tmul])
    rw [LinearMap.baseChange_tmul] at e
    exact (tmul_eq_zero_iff_of_ne_zero ha _).mp e

end HodgeConjecture.EtaleRuling
