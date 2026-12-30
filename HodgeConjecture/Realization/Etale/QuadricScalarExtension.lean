module

public import HodgeConjecture.Realization.Etale.QuadricBettiComparison
public import HodgeConjecture.Realization.Etale.QuadricVanishingLine
public import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# Scalar extension of the ruling comparison

For every nonzero input on the line the comparison remains injective
after extending Betti scalars. Under the two finite-level computations
it is an equivalence. It is normalized on the projection classes and
does not identify a general Artin comparison map.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricBettiEtale

open ProjectiveLineProductBetti ProjectiveLineProductSpanning QuadricEtale
open scoped TensorProduct

variable (ℓ : ℕ) [Fact ℓ.Prime] (a : QuadricEtale.Line ℓ)

abbrev Betti := ℚ_[ℓ] ⊗[ℚ] ProductH2

def extended : Betti ℓ →ₗ[ℚ_[ℓ]] Surface ℓ :=
  (comparison ℓ a).liftBaseChange ℚ_[ℓ]

theorem extended_tmul (r : ℚ_[ℓ]) (z : ProductH2) :
    extended ℓ a (r ⊗ₜ[ℚ] z) = r • comparison ℓ a z := rfl

theorem extended_delta :
    extended ℓ a (1 ⊗ₜ[ℚ] QuadricReflection.delta) = aVanishingCycle ℓ a := by
  rw [extended_tmul, one_smul, comparison_delta]

theorem extended_swap (z : Betti ℓ) :
    extended ℓ a ((ProjectiveLineProductGraph.swap.baseChange ℚ_[ℓ]) z) =
      QuadricEtale.swap ℓ (extended ℓ a z) := by
  induction z using TensorProduct.inductionOn with
  | tmul r z =>
    rw [LinearMap.baseChange_tmul, extended_tmul, extended_tmul, comparison_swap, map_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem two_coordinates (z : Betti ℓ) : ∃ x y : ℚ_[ℓ],
    z = x ⊗ₜ[ℚ] firstClass + y ⊗ₜ[ℚ] secondClass := by
  induction z using TensorProduct.inductionOn with
  | tmul r z =>
    obtain ⟨x,y,rfl⟩ := classes_span z
    exact ⟨x • r, y • r, by rw [TensorProduct.tmul_add, TensorProduct.smul_tmul,
      TensorProduct.smul_tmul]⟩
  | add u v hu hv =>
    obtain ⟨x,y,rfl⟩ := hu
    obtain ⟨s,t,rfl⟩ := hv
    exact ⟨x+s, y+t, by rw [TensorProduct.add_tmul, TensorProduct.add_tmul, add_add_add_comm]⟩

theorem extended_injective (ha : a ≠ 0) : Function.Injective (extended ℓ a) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨x,y,rfl⟩ := two_coordinates ℓ z
  rw [map_add, extended_tmul, extended_tmul, comparison_first, comparison_second] at hz
  have hy := congrArg (probe ℓ) hz
  rw [map_add, map_smul, map_smul, probe_first, probe_second, smul_zero, zero_add,
    map_zero] at hy
  have ey := (smul_eq_zero.mp hy).resolve_right ha
  have hx := congrArg (restrict ℓ) hz
  rw [ey, zero_smul, add_zero, map_smul, restrict_first, map_zero] at hx
  have ex := (smul_eq_zero.mp hx).resolve_right ha
  rw [ex, ey, TensorProduct.zero_tmul, TensorProduct.zero_tmul, add_zero]

variable (c : LineCoordinates ℓ)

/-- Compatible degree coordinates on the line identify the image
exactly, even without a computation for the product. -/
theorem extended_range :
    LinearMap.range (extended ℓ (generator ℓ c)) = rulings ℓ := by
  ext z
  rw [LinearMap.mem_range, rulings, Submodule.mem_sup]
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨x,y,rfl⟩ := two_coordinates ℓ u
    refine ⟨_, ⟨x • generator ℓ c, rfl⟩, _, ⟨y • generator ℓ c, rfl⟩, ?_⟩
    rw [map_smul, map_smul, map_add, extended_tmul, extended_tmul,
      comparison_first, comparison_second]
  · rintro ⟨_, ⟨u,rfl⟩, _, ⟨v,rfl⟩, rfl⟩
    refine ⟨(c.rationalEquiv u) ⊗ₜ[ℚ] firstClass + (c.rationalEquiv v) ⊗ₜ[ℚ] secondClass, ?_⟩
    rw [map_add, extended_tmul, extended_tmul, comparison_first, comparison_second,
      ← map_smul, ← map_smul, generator, ← map_smul, ← map_smul]
    simp only [smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]

def rulingEquiv (h : QuadricBound ℓ) : Betti ℓ ≃ₗ[ℚ_[ℓ]] Surface ℓ :=
  LinearEquiv.ofBijective (extended ℓ (generator ℓ c))
    ⟨extended_injective ℓ _ (generator_ne_zero ℓ c),
      LinearMap.range_eq_top.mp ((extended_range ℓ c).trans
        ((kernel_eq_signed_iff ℓ).mp (fixed_diagonal_of_bound ℓ
          (sizeBound_of_coordinates ℓ c h)).2))⟩

theorem rulingEquiv_delta (h : QuadricBound ℓ) :
    rulingEquiv ℓ c h (1 ⊗ₜ[ℚ] QuadricReflection.delta) =
      aVanishingCycle ℓ (generator ℓ c) :=
  extended_delta ℓ _

end HodgeConjecture.QuadricBettiEtale
