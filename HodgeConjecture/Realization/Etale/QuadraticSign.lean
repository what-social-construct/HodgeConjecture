module

public import HodgeConjecture.LinearAlgebra.PadicQuadratic
public import HodgeConjecture.Realization.Etale.CoefficientDescent
public import HodgeConjecture.Realization.Etale.ChartBaseChange

/-!
# The quadratic coefficient sign and the signed ruling

A class negated by coefficient conjugation is a unique multiple of
the quadratic generator with an original vector as coefficient.
This converts the unresolved first-chart test into an equivalent
test on a single eigenspace, including at the prime two. Combining
conjugation with ruling exchange also detects the entire obstruction.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleRuling

open GaloisDescent PadicQuadratic QuadricEtale EtaleTate
open scoped TensorProduct

variable (ℓ : ℕ) [Fact ℓ.Prime]

section

variable {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V]

theorem tensor_expansion (x : Coefficients ℓ ⊗[ℚ_[ℓ]] V) :
    ∃ u v : V, x = (1 : Coefficients ℓ) ⊗ₜ[ℚ_[ℓ]] u + omega ℓ ⊗ₜ[ℚ_[ℓ]] v := by
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    refine ⟨a.re • v, a.im • v, ?_⟩
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul,
      omega, QuadraticAlgebra.re_smul_add_im_smul]
  | add x y hx hy =>
    obtain ⟨u, v, rfl⟩ := hx
    obtain ⟨s, t, rfl⟩ := hy
    exact ⟨u + s, v + t, by rw [TensorProduct.tmul_add, TensorProduct.tmul_add,
      add_add_add_comm]⟩

theorem omega_tmul_injective :
    Function.Injective (fun v : V ↦ omega ℓ ⊗ₜ[ℚ_[ℓ]] v) := by
  intro u v h
  apply sub_eq_zero.mp
  apply (tmul_eq_zero_iff_of_ne_zero (K := ℚ_[ℓ]) (omega_ne_zero ℓ) (u - v)).mp
  rw [TensorProduct.tmul_sub, sub_eq_zero]
  exact h

theorem anti_tensor_iff (x : Coefficients ℓ ⊗[ℚ_[ℓ]] V) :
    scalarAction (conjugation ℓ) x = -x ↔ ∃! v : V, omega ℓ ⊗ₜ[ℚ_[ℓ]] v = x := by
  constructor
  · intro h
    obtain ⟨u, v, rfl⟩ := tensor_expansion ℓ x
    rw [map_add, scalarAction_tmul, map_one, scalarAction_tmul, conjugation_omega,
      TensorProduct.neg_tmul, neg_add] at h
    have e := add_right_cancel h
    rw [← add_eq_zero_iff_eq_neg, ← two_smul ℚ_[ℓ], smul_eq_zero, or_iff_right two_ne_zero] at e
    rw [e, zero_add]
    exact ⟨v, rfl, fun _ he ↦ omega_tmul_injective ℓ he⟩
  · rintro ⟨v, rfl, _⟩
    rw [scalarAction_tmul, conjugation_omega, TensorProduct.neg_tmul]

end

/-- Every class negated by conjugation in the joint kernel has one
coefficient in the original ℓ-adic field. -/
theorem anti_signed_iff (x : Coefficients ℓ ⊗[ℚ_[ℓ]] Surface ℓ) :
    (scalarAction (conjugation ℓ) x = -x ∧
      (QuadricEtale.restrict ℓ).baseChange (Coefficients ℓ) x = 0 ∧
      ∀ i j, (pull ℓ 2 (corner i j)).baseChange (Coefficients ℓ) x = 0) ↔
      ∃! c : ℚ_[ℓ], omega ℓ ⊗ₜ[ℚ_[ℓ]] (c • normalizedCycle ℓ) = x := by
  constructor
  · rintro ⟨h, hd, hc⟩
    obtain ⟨v, rfl, _⟩ := (anti_tensor_iff ℓ _).mp h
    simp only [LinearMap.baseChange_tmul, tmul_eq_zero_iff_of_ne_zero (omega_ne_zero ℓ)] at hd hc
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ((rational_signed_iff ℓ v).mp ⟨hd, hc⟩)
    exact ⟨c, rfl, fun _ he ↦ smul_left_injective _ (normalizedCycle_ne_zero ℓ)
      (omega_tmul_injective ℓ he)⟩
  · rintro ⟨c, rfl, _⟩
    refine ⟨by rw [scalarAction_tmul, conjugation_omega, TensorProduct.neg_tmul], ?_, ?_⟩
    · rw [LinearMap.baseChange_tmul, map_smul, (normalizedCycle_properties ℓ).1,
        smul_zero, TensorProduct.tmul_zero]
    · intro i j
      rw [LinearMap.baseChange_tmul, map_smul, normalizedCycle_chart,
        smul_zero, TensorProduct.tmul_zero]

/-- Testing only the anti-invariant classes detects the same obstruction. -/
theorem rationalCorner_iff_quadratic_test :
    RationalCorner ℓ ↔ ∀ x : Coefficients ℓ ⊗[ℚ_[ℓ]] Surface ℓ,
      (QuadricEtale.restrict ℓ).baseChange (Coefficients ℓ) x = 0 →
      scalarAction (conjugation ℓ) x = -x →
      (pull ℓ 2 j₀).baseChange (Coefficients ℓ) x = 0 :=
  rationalCorner_iff_anti_test ℓ _ (conjugation ℓ) (omega ℓ)
    (omega_ne_zero ℓ) (conjugation_omega ℓ)

/-- The full anti-invariant diagonal kernel is one original line exactly
when the rational first-chart criterion holds. -/
theorem rationalCorner_iff_anti_line :
    RationalCorner ℓ ↔ ∀ x : Coefficients ℓ ⊗[ℚ_[ℓ]] Surface ℓ,
      (QuadricEtale.restrict ℓ).baseChange (Coefficients ℓ) x = 0 →
      scalarAction (conjugation ℓ) x = -x →
      ∃! c : ℚ_[ℓ], omega ℓ ⊗ₜ[ℚ_[ℓ]] (c • normalizedCycle ℓ) = x := by
  constructor
  · intro h x hd hs
    apply (anti_signed_iff ℓ x).mp
    exact ⟨hs, hd, fun i j ↦
      DFunLike.congr_fun (chart_zero_baseChange ℓ (Coefficients ℓ) h i j) x⟩
  · intro h
    apply (rationalCorner_iff_quadratic_test ℓ).mpr
    intro x hd hs
    exact ((anti_signed_iff ℓ x).mpr (h x hd hs)).2.2 false false

/-- On the joint kernel, the fixed classes for exchange followed by
conjugation are exactly the original multiples of the quadratic signed class. -/
theorem twisted_signed_iff (x : Coefficients ℓ ⊗[ℚ_[ℓ]] Surface ℓ) :
    (scalarAction (conjugation ℓ) ((QuadricEtale.swap ℓ).baseChange (Coefficients ℓ) x) = x ∧
      (QuadricEtale.restrict ℓ).baseChange (Coefficients ℓ) x = 0 ∧
      ∀ i j, (pull ℓ 2 (corner i j)).baseChange (Coefficients ℓ) x = 0) ↔
      ∃! c : ℚ_[ℓ], omega ℓ ⊗ₜ[ℚ_[ℓ]] (c • normalizedCycle ℓ) = x := by
  rw [← anti_signed_iff]
  have hs (hd : (QuadricEtale.restrict ℓ).baseChange (Coefficients ℓ) x = 0)
      (hc : ∀ i j, (pull ℓ 2 (corner i j)).baseChange (Coefficients ℓ) x = 0) :
      (QuadricEtale.swap ℓ).baseChange (Coefficients ℓ) x = -x := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp
      ((rational_signed_baseChange ℓ _ x).mp ⟨hd, hc⟩)
    rw [map_smul, LinearMap.baseChange_tmul, (normalizedCycle_properties ℓ).2.1,
      TensorProduct.tmul_neg, smul_neg]
  constructor
  · rintro ⟨h, hd, hc⟩
    rw [hs hd hc, map_neg, neg_eq_iff_eq_neg] at h
    exact ⟨h, hd, hc⟩
  · rintro ⟨h, hd, hc⟩
    exact ⟨by rw [hs hd hc, map_neg, h, neg_neg], hd, hc⟩

/-- Both exchange signs survive the combined fixed-point test. The sum
uses coefficient one and the difference uses the quadratic generator. -/
theorem rationalCorner_iff_twisted_test :
    RationalCorner ℓ ↔ ∀ x : Coefficients ℓ ⊗[ℚ_[ℓ]] Surface ℓ,
      (QuadricEtale.restrict ℓ).baseChange (Coefficients ℓ) x = 0 →
      scalarAction (conjugation ℓ) ((QuadricEtale.swap ℓ).baseChange (Coefficients ℓ) x) = x →
      (pull ℓ 2 j₀).baseChange (Coefficients ℓ) x = 0 := by
  constructor
  · intro h x _ _
    exact DFunLike.congr_fun (chart_zero_baseChange ℓ (Coefficients ℓ) h false false) x
  · intro h z hz
    have hp := h ((1 : Coefficients ℓ) ⊗ₜ[ℚ_[ℓ]] (z + QuadricEtale.swap ℓ z))
      (by rw [LinearMap.baseChange_tmul, map_add, restrict_swap, hz, add_zero,
        TensorProduct.tmul_zero])
      (by rw [LinearMap.baseChange_tmul, map_add, QuadricEtale.involutive ℓ,
        scalarAction_tmul, map_one, add_comm])
    have hm := h (omega ℓ ⊗ₜ[ℚ_[ℓ]] (z - QuadricEtale.swap ℓ z))
      (by rw [LinearMap.baseChange_tmul, map_sub, restrict_swap, sub_self,
        TensorProduct.tmul_zero])
      (by rw [LinearMap.baseChange_tmul, map_sub, QuadricEtale.involutive ℓ,
        scalarAction_tmul, conjugation_omega, TensorProduct.neg_tmul,
        ← TensorProduct.tmul_neg, neg_sub])
    rw [LinearMap.baseChange_tmul, tmul_eq_zero_iff_of_ne_zero one_ne_zero, map_add] at hp
    rw [LinearMap.baseChange_tmul, tmul_eq_zero_iff_of_ne_zero (omega_ne_zero ℓ),
      map_sub, sub_eq_zero] at hm
    rw [← hm, ← two_smul ℚ_[ℓ], smul_eq_zero, or_iff_right two_ne_zero] at hp
    exact hp

/-- The full twisted fixed locus on the diagonal kernel equals the
quadratic signed line exactly when the original chart test holds. -/
theorem rationalCorner_iff_twisted_line :
    RationalCorner ℓ ↔ ∀ x : Coefficients ℓ ⊗[ℚ_[ℓ]] Surface ℓ,
      (QuadricEtale.restrict ℓ).baseChange (Coefficients ℓ) x = 0 →
      scalarAction (conjugation ℓ) ((QuadricEtale.swap ℓ).baseChange (Coefficients ℓ) x) = x →
      ∃! c : ℚ_[ℓ], omega ℓ ⊗ₜ[ℚ_[ℓ]] (c • normalizedCycle ℓ) = x := by
  constructor
  · intro h x hd hs
    apply (twisted_signed_iff ℓ x).mp
    exact ⟨hs, hd, fun i j ↦
      DFunLike.congr_fun (chart_zero_baseChange ℓ (Coefficients ℓ) h i j) x⟩
  · intro h
    apply (rationalCorner_iff_twisted_test ℓ).mpr
    intro x hd hs
    exact ((twisted_signed_iff ℓ x).mpr (h x hd hs)).2.2 false false

end HodgeConjecture.EtaleRuling
