module

public import HodgeConjecture.Realization.Etale.AdicGenerator
public import HodgeConjecture.Realization.Etale.QuadricReconstruction

/-!
# The signed line on the quadric

Two geometric inputs are isolated here. Compatible degree coordinates
on H² of the projective line provide one nonzero generator. A separate
cardinality bound on H² of the surface ensures it accounts for the
whole fixed-diagonal kernel.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricEtale

open AlgebraicGeometry CategoryTheory EtaleTate QuadricFixedDiagonal

variable (ℓ : ℕ) [Fact ℓ.Prime]

abbrev LineCoordinates := EtaleAdic.Tower.Coordinates (tower ℓ 2 (projectiveLine ℂ))

/-- The generator normalized to coordinate one. -/
def generator (c : LineCoordinates ℓ) : Line ℓ := c.rationalEquiv.symm 1

theorem generator_ne_zero (c : LineCoordinates ℓ) : generator ℓ c ≠ 0 :=
  (map_ne_zero_iff _ c.rationalEquiv.symm.injective).mpr one_ne_zero

theorem signed_generator_ne_zero (c : LineCoordinates ℓ) :
    aVanishingCycle ℓ (generator ℓ c) ≠ 0 :=
  signed_ne_zero ℓ (generator_ne_zero ℓ c)

theorem signed_range (c : LineCoordinates ℓ) :
    LinearMap.range (aVanishingCycle ℓ) =
      Submodule.span ℚ_[ℓ] {aVanishingCycle ℓ (generator ℓ c)} := by
  ext z
  rw [LinearMap.mem_range, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨c.rationalEquiv a, ?_⟩
    rw [← map_smul, generator, ← map_smul, smul_eq_mul, mul_one,
      LinearEquiv.symm_apply_apply]
  · rintro ⟨r,rfl⟩
    exact ⟨_, map_smul (aVanishingCycle ℓ) r (generator ℓ c)⟩

/-- Finiteness and the expected upper bound for the order on the quadric. -/
def QuadricBound : Prop :=
  ∀ n, Finite ((tower ℓ 2 (projectiveLineProduct ℂ)).obj n) ∧
    Nat.card ((tower ℓ 2 (projectiveLineProduct ℂ)).obj n) ≤ (ℓ ^ n) ^ 2

theorem sizeBound_of_coordinates (c : LineCoordinates ℓ) (h : QuadricBound ℓ) :
    SizeBound ℓ := by
  intro n
  refine ⟨(h n).1, ?_⟩
  have hn : Nat.card (ZMod (ℓ ^ n)) = ℓ ^ n := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [Nat.card_congr (c.coord n).toEquiv, hn]
  exact (h n).2

/-- The image, fixed-diagonal kernel and nonzero signed line coincide
under the two finite-level computations. -/
theorem vanishing_line (c : LineCoordinates ℓ) (h : QuadricBound ℓ) :
    LinearMap.range (swap ℓ - 1) = LinearMap.ker (restrict ℓ) ∧
    LinearMap.ker (restrict ℓ) =
      Submodule.span ℚ_[ℓ] {aVanishingCycle ℓ (generator ℓ c)} ∧
    aVanishingCycle ℓ (generator ℓ c) ≠ 0 := by
  obtain ⟨hi, hk⟩ := fixed_diagonal_of_bound ℓ (sizeBound_of_coordinates ℓ c h)
  exact ⟨hi, hk.trans (signed_range ℓ c), signed_generator_ne_zero ℓ c⟩

end HodgeConjecture.QuadricEtale
