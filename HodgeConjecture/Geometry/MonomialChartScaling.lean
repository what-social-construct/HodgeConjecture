module

public import HodgeConjecture.Geometry.DiagonalTranslation

/-!
# Rescaling homogeneous coordinates on two degree-one charts

Evaluations normalized at different degree-one elements give the same
morphism to Proj when they differ by the corresponding power of the
change of scale. Both evaluations factor through the product chart.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.MonomialChart

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

/-- A change of normalization agrees on Proj over an arbitrary base ring. -/
theorem specToProj_rescale {A B σ : Type} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (f g : A) (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) (φ ψ : A →+* B)
    (hφ : φ f = 1) (hψ : ψ g = 1)
    (hscale : ∀ (n : ℕ) (x : A), x ∈ 𝒜 n → φ x = ψ x * φ g ^ n) :
    specToProj 𝒜 f hf φ hφ = specToProj 𝒜 g hg ψ hψ := by
  have hinv : φ g * ψ f = 1 := by
    rw [mul_comm, ← pow_one (φ g), ← hscale 1 f hf, hφ]
  have hfg : φ (f * g) * ψ f = 1 := by
    rw [map_mul, hφ, one_mul, hinv]
  let χ : Away 𝒜 (f * g) →+* B :=
    (Localization.awayLift φ (f * g) (isUnit_iff_exists_inv.mpr ⟨ψ f, hfg⟩)).comp
      (algebraMap (Away 𝒜 (f * g)) (Localization.Away (f * g)))
  have hχ (n : ℕ) (x : A) (hx : x ∈ 𝒜 (n • (1 + 1 : ℕ))) :
      χ (Away.mk 𝒜 (SetLike.mul_mem_graded hf hg) n x hx) = φ x * ψ f ^ n := by
    simp only [χ, RingHom.coe_comp, Function.comp_apply,
      HomogeneousLocalization.algebraMap_apply, Away.val_mk]
    rw [Localization.awayLift_mk (hv := hfg)]
  have hleft : χ.comp (awayMap 𝒜 hg (rfl : f * g = f * g)) =
      evaluateAway 𝒜 f φ hφ := by
    apply RingHom.ext
    intro a
    obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective 𝒜 hf a
    rw [RingHom.comp_apply, awayMap_mk, hχ, evaluateAway_mk, map_mul, map_pow,
      mul_assoc, ← mul_pow, hinv, one_pow, mul_one]
  have hright : χ.comp (awayMap 𝒜 hf (mul_comm f g)) =
      evaluateAway 𝒜 g ψ hψ := by
    apply RingHom.ext
    intro a
    obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective 𝒜 hg a
    have hx' : x ∈ 𝒜 n := by simpa using hx
    rw [RingHom.comp_apply, awayMap_mk, hχ, evaluateAway_mk, map_mul, map_pow,
      hφ, one_pow, mul_one, hscale n x hx', mul_assoc, ← mul_pow, hinv, one_pow, mul_one]
  simp only [specToProj, ← hleft, ← hright, CommRingCat.ofHom_comp,
    Spec.map_comp, Category.assoc, Proj.SpecMap_awayMap_awayι]

end HodgeConjecture.MonomialChart
