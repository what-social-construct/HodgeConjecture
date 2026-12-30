module

public import HodgeConjecture.Realization.Etale.QuadricKummer
public import HodgeConjecture.Realization.Etale.TowerBound

/-!
# Reduction to a single coefficient group

For a fixed prime the upper estimate in degree two need only be checked
at level one. On the quadric this is equivalent to surjectivity of the
pair of Kummer pullbacks at that level.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleLine

open AlgebraicGeometry EtaleTate

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- For the line the upper estimate modulo ℓ suffices for all levels. -/
theorem lineBound_of_prime
    (h : Finite (smallH ℓ 2 (projectiveLine ℂ) 1) ∧
      Nat.card (smallH ℓ 2 (projectiveLine ℂ) 1) ≤ ℓ) :
    LineBound ℓ := by
  intro n
  have hn := smallH_bound (projectiveLineStructureMorphism ℂ).1 ℓ 2 ℓ h n
  have := hn.1
  let e := (stageEquiv ℓ 2 (projectiveLine ℂ) n).toEquiv
  exact ⟨Finite.of_equiv _ e.symm, (Nat.card_congr e).le.trans hn.2⟩

end HodgeConjecture.EtaleLine

namespace HodgeConjecture.QuadricEtale

open AlgebraicGeometry EtaleTate

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- A single finite-coefficient estimate on the surface. -/
def PrimeQuadricBound : Prop :=
  Finite (smallH ℓ 2 (projectiveLineProduct ℂ) 1) ∧
    Nat.card (smallH ℓ 2 (projectiveLineProduct ℂ) 1) ≤ ℓ ^ 2

theorem smallQuadricBound_iff_prime : SmallQuadricBound ℓ ↔ PrimeQuadricBound ℓ := by
  constructor
  · intro h
    simpa only [PrimeQuadricBound, pow_one] using h 1
  · intro h n
    have hn := smallH_bound (projectiveLineProductStructureMorphism ℂ) ℓ 2 (ℓ ^ 2) h n
    rwa [← pow_mul, Nat.mul_comm 2 n, pow_mul] at hn

/-- At level one the remaining estimate is equivalent to generation
by the two specific Kummer pullbacks. -/
theorem primeBound_iff_kummerPair_surjective :
    PrimeQuadricBound ℓ ↔ Function.Surjective (kummerPair ℓ 1) := by
  constructor
  · intro h
    exact (kummerPair_bijective ℓ (quadricBound_of_small ℓ
      ((smallQuadricBound_iff_prime ℓ).mpr h)) 1).surjective
  · intro h
    let e := (stageEquiv ℓ 2 (projectiveLineProduct ℂ) 1).toEquiv
    have hs := e.surjective.comp h
    refine ⟨Finite.of_surjective _ hs, (Nat.card_le_card_of_surjective _ hs).trans ?_⟩
    have hc : Nat.card (ZMod (ℓ ^ 1)) = ℓ ^ 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card]
    rw [Nat.card_prod, hc, pow_one, sq]

/-- The normalized kernel theorem needs only the estimate modulo ℓ. -/
theorem normalized_vanishing_line_of_prime (h : PrimeQuadricBound ℓ) :
    LinearMap.range (swap ℓ - 1) = LinearMap.ker (restrict ℓ) ∧
    LinearMap.ker (restrict ℓ) = Submodule.span ℚ_[ℓ] {normalizedCycle ℓ} ∧
    normalizedCycle ℓ ≠ 0 :=
  normalized_vanishing_line ℓ ((smallQuadricBound_iff_prime ℓ).mpr h)

end HodgeConjecture.QuadricEtale
