module

public import HodgeConjecture.Realization.Etale.ChartDenominators
public import HodgeConjecture.Realization.Etale.IntegralChartKernel

/-!
# The rational signed line inside the joint chart kernel

Intersecting the diagonal kernel with the four chart kernels isolates
the normalized vanishing line unconditionally. For the full diagonal kernel
it suffices to check the first chart on rational classes in that kernel.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleRuling

open AlgebraicGeometry CategoryTheory Opposite EtaleCohomology CategoryTheory.Limits
open EtaleLine

open QuadricEtale EtaleTate
open scoped TensorProduct

variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem normalizedCycle_chart (i j : Bool) :
    pull ℓ 2 (corner i j) (normalizedCycle ℓ) = 0 := by
  rw [← integralCycle_rational, pull, LinearMap.baseChange_tmul, integralCycle_chart,
    TensorProduct.tmul_zero]

/-- Rational form of the signed chart calculation. -/
theorem rational_signed_iff (x : Surface ℓ) :
    (QuadricEtale.restrict ℓ x = 0 ∧ ∀ i j, pull ℓ 2 (corner i j) x = 0) ↔
      x ∈ Submodule.span ℚ_[ℓ] {normalizedCycle ℓ} := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨hd, hc⟩
    obtain ⟨r, y, hr, hy, hd', hc'⟩ := clear_chart_denominators ℓ x hd hc
    obtain ⟨s, rfl, _⟩ := (integral_signed_iff ℓ y).mp ⟨hd', hc'⟩
    refine ⟨r⁻¹ * algebraMap ℤ_[ℓ] ℚ_[ℓ] s, ?_⟩
    rw [mul_smul, algebraMap_smul, ← integralCycle_rational]
    have h := map_smul (TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] (integral ℓ 2 quadric) 1) s
      (integralCycle ℓ)
    change (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] (s • integralCycle ℓ) =
      s • ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] integralCycle ℓ) at h
    rw [← h, ← hy, inv_smul_smul₀ hr]
  · rintro ⟨a, rfl⟩
    constructor
    · rw [map_smul, (normalizedCycle_properties ℓ).1, smul_zero]
    · intro i j
      rw [map_smul, normalizedCycle_chart, smul_zero]

/-- Test the diagonal kernel on one plane, in rational cohomology. -/
def RationalCorner : Prop :=
  ∀ x : Surface ℓ, QuadricEtale.restrict ℓ x = 0 → pull ℓ 2 j₀ x = 0

private theorem line_corner_zero (h : RationalCorner ℓ) (a : Line ℓ) :
    pull ℓ 2 (chartMap false) a = 0 := by
  have he := h (aVanishingCycle ℓ a) (restrict_aVanishingCycle ℓ a)
  change pull ℓ 2 j₀ (pull ℓ 2 (pullback.snd pL pL) a -
    pull ℓ 2 (pullback.fst pL pL) a) = 0 at he
  rw [map_sub, sub_eq_zero, pull_pull, pull_pull, corner_snd, corner_fst] at he
  have e := congrArg (pull ℓ 2 (atOneA pA)) he
  have hs : atOneA pA ≫ pullback.snd pA pA =
      pA ≫ oneG ≫ projectiveLineOverlapYInclusion ℂ := by
    simp [atOneA, atOne, fromY, baseMap]
  have hz (f : pt ⟶ line) : pull ℓ 2 f = 0 := by
    have hz' : integralPull ℓ 2 f = 0 := by
      apply LinearMap.ext
      intro z
      apply Subtype.ext
      funext n
      exact (QuadricEtale.point ℓ n).elim _ _
    rw [pull, hz', LinearMap.baseChange_zero]
  rw [pull_pull, pull_pull, ← Category.assoc, atOneA_fst, Category.id_comp,
    ← Category.assoc, hs, Category.assoc, ← pull_pull ℓ 2 pA, hz,
    LinearMap.zero_apply, map_zero] at e
  exact e

theorem rationalCorner_iff_all : RationalCorner ℓ ↔
    ∀ x : Surface ℓ, ∀ i j, pull ℓ 2 (corner i j) x = 0 := by
  constructor
  · intro h x i j
    have hj (y : Surface ℓ) : pull ℓ 2 j₀ y = 0 := by
      have hz := h (y - second ℓ (QuadricEtale.restrict ℓ y))
        (by rw [map_sub, restrict_second, sub_self])
      change pull ℓ 2 j₀ (y - pull ℓ 2 (pullback.snd pL pL) (QuadricEtale.restrict ℓ y)) = 0 at hz
      rw [map_sub, pull_pull, corner_snd, ← pull_pull, line_corner_zero ℓ h,
        map_zero, sub_zero] at hz
      exact hz
    obtain ⟨f, hf⟩ := corner_transport i j
    rw [← hf, ← pull_pull, hj]
  · exact fun h x _ ↦ h x false false

/-- The full rational line is equivalent to the single residual chart test.
The reverse implication uses only the vanishing of the normalized class there. -/
theorem kernel_iff_rationalCorner :
    LinearMap.ker (QuadricEtale.restrict ℓ) = Submodule.span ℚ_[ℓ] {normalizedCycle ℓ} ↔
      RationalCorner ℓ := by
  constructor
  · intro he x hd
    have hx : x ∈ LinearMap.ker (QuadricEtale.restrict ℓ) := hd
    rw [he] at hx
    exact ((rational_signed_iff ℓ x).mpr hx).2 false false
  · intro h
    ext x
    rw [LinearMap.mem_ker, ← rational_signed_iff]
    exact ⟨fun hd ↦ ⟨hd, (rationalCorner_iff_all ℓ).mp h x⟩, And.left⟩

theorem normalized_vanishing_line_of_rationalCorner (h : RationalCorner ℓ) :
    LinearMap.range (swap ℓ - 1) = LinearMap.ker (QuadricEtale.restrict ℓ) ∧
    LinearMap.ker (QuadricEtale.restrict ℓ) = Submodule.span ℚ_[ℓ] {normalizedCycle ℓ} ∧
    normalizedCycle ℓ ≠ 0 := by
  have he := (kernel_iff_rationalCorner ℓ).mpr h
  refine ⟨le_antisymm (image_le_kernel ℓ) ?_, he, normalizedCycle_ne_zero ℓ⟩
  rw [he, Submodule.span_singleton_le_iff_mem]
  exact signed_le_image ℓ ⟨rationalHyperplane ℓ, rfl⟩

end HodgeConjecture.EtaleRuling
