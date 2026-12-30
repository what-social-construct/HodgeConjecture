module

public import HodgeConjecture.Realization.Etale.RootsSequence
public import HodgeConjecture.Realization.Etale.TowerComparison
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Propagating an order bound through the Tate tower

Exactness at the middle term bounds its cardinality by the product of
the two outer cardinalities. Applied to the successive roots-of-unity
sequences, this reduces every upper bound to the first level.
-/

@[expose] public section

set_option autoImplicit false

namespace HodgeConjecture.EtaleTate

open AlgebraicGeometry CategoryTheory EtaleCohomology

attribute [local instance] smallGrothendieck

private theorem card_middle {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (f : A →+ B) (g : B →+ C)
    (h : ∀ y, g y = 0 → ∃ x, f x = y) {a c : ℕ}
    (ha : Finite A ∧ Nat.card A ≤ a) (hc : Finite C ∧ Nat.card C ≤ c) :
    Finite B ∧ Nat.card B ≤ a * c := by
  have := ha.1
  have := hc.1
  let lift : A × C → B := fun t ↦ f t.1 + Function.invFun g t.2
  have surj : Function.Surjective lift := by
    intro y
    obtain ⟨x, hx⟩ := h (y - Function.invFun g (g y)) (by
      rw [map_sub, sub_eq_zero]
      exact (Function.invFun_eq ⟨y, rfl⟩).symm)
    exact ⟨(x, g y), by change f x + _ = _; rw [hx, sub_add_cancel]⟩
  refine ⟨Finite.of_surjective lift surj, (Nat.card_le_card_of_surjective lift surj).trans ?_⟩
  rw [Nat.card_prod]
  exact Nat.mul_le_mul ha.2 hc.2

/-- A bound on Hⁱ with μ_ℓ coefficients propagates to μ_(ℓ^n) for all n. -/
theorem smallH_bound {X : Scheme.{0}} (p : X ⟶ Spec (.of ℂ)) (ℓ : ℕ) [Fact ℓ.Prime]
    (i b : ℕ) (h : Finite (smallH ℓ i X 1) ∧ Nat.card (smallH ℓ i X 1) ≤ b) (n : ℕ) :
    Finite (smallH ℓ i X n) ∧ Nat.card (smallH ℓ i X n) ≤ b ^ n := by
  induction n with
  | zero =>
    have hz (x : smallH ℓ i X 0) : x = 0 := by
      have hx : (ℓ ^ 0 : ℕ) • x = 0 := (smallTower ℓ i X).killed 0 x
      rwa [pow_zero, one_smul] at hx
    have : Subsingleton (smallH ℓ i X 0) := ⟨fun x y ↦ (hz x).trans (hz y).symm⟩
    exact ⟨inferInstance, by rw [Nat.card_unique, pow_zero]⟩
  | succ n ih =>
    rw [pow_succ']
    exact card_middle (Sheaf.H.map (rootsSequence X ℓ n).f i)
      (Sheaf.H.map (rootsSequence X ℓ n).g i)
      (Sheaf.H.longSequence_exact₂ (rootsSequence_exact p ℓ n)) h ih

end HodgeConjecture.EtaleTate
