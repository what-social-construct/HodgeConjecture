module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Module.BigOperators

/-!
# Characters of the diagonal torus on ordered pairs

Conjugation by a diagonal matrix multiplies the entry with input i and
output j by t j / t i. The corresponding integral weights distinguish
all unequal ordered pairs. Their span consists exactly of the characters
trivial on simultaneous scaling.
-/

@[expose] public section

set_option autoImplicit false

namespace HodgeConjecture.DiagonalWeights

universe u v

variable {I : Type u} [DecidableEq I]

/-- The weight of the arrow from p.1 to p.2 under diagonal conjugation. -/
def weight (p : I × I) : I → ℤ := Pi.single p.2 1 - Pi.single p.1 1

@[simp] theorem weight_self (i : I) : weight (i,i) = 0 := sub_self _

theorem weight_eq_zero_iff (p : I × I) : weight p = 0 ↔ p.1 = p.2 := by
  rcases p with ⟨i,j⟩
  constructor
  · intro h
    by_contra hne
    have e := congrFun h i
    simp [weight, hne] at e
  · rintro (rfl : i = j)
    exact weight_self i

/-- Each nonzero weight recovers its two endpoints, including their order. -/
theorem weight_eq_weight_iff_of_ne {p q : I × I} (hp : p.1 ≠ p.2) :
    weight p = weight q ↔ p = q := by
  refine ⟨fun h ↦ Prod.ext ?_ ?_, congrArg weight⟩
  · by_contra hne
    have e := congrFun h p.1
    simp only [weight, Pi.sub_apply, Pi.single_apply, hp, hne,
      ite_true, ite_false] at e
    split at e <;> contradiction
  · by_contra hne
    have e := congrFun h p.2
    simp only [weight, Pi.sub_apply, Pi.single_apply, hp.symm, hne,
      ite_true, ite_false] at e
    split at e <;> contradiction

theorem weight_injOn : Set.InjOn (weight (I := I)) {p | p.1 ≠ p.2} :=
  fun _ hp _ _ h ↦ (weight_eq_weight_iff_of_ne hp).mp h

variable [Fintype I]

theorem eval_weight {k : Type v} [Field k] (t : I → kˣ) (i j : I) :
    (∏ s, t s ^ (weight (i,j) s)) = t j / t i := by
  have eval_single (a : I) : (∏ s, t s ^ ((Pi.single a 1 : I → ℤ) s)) = t a := by
    rw [Finset.prod_eq_single a]
    · simp
    · intro s _ hs
      simp [hs]
    · simp
  simp only [weight, Pi.sub_apply, zpow_sub, ← div_eq_mul_inv, Finset.prod_div_distrib,
    eval_single]

theorem sum_weight (p : I × I) : ∑ s, weight p s = 0 := by
  simp [weight, Pi.single_apply, Finset.sum_sub_distrib]

/-- Any chosen base index gives an integral expansion of every zero-sum vector. -/
theorem expand (a : I) (x : I → ℤ) (hx : ∑ s, x s = 0) :
    ∑ i, x i • weight (a,i) = x := by
  simp only [weight, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hx,
    zero_smul, sub_zero]
  funext s
  simp [Pi.single_apply, mul_ite]

/-- The generated lattice is the full sum-zero lattice, even for an empty index set. -/
theorem mem_span_weight_iff (x : I → ℤ) :
    x ∈ Submodule.span ℤ (Set.range (weight (I := I))) ↔ ∑ s, x s = 0 := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p,rfl⟩ := hy
      exact sum_weight p
    | zero => simp
    | add x y _ _ hx hy => simp [Finset.sum_add_distrib, hx, hy]
    | smul c y _ hy => simp only [Pi.smul_apply, ← Finset.smul_sum, hy, smul_zero]
  · intro hx
    rcases isEmpty_or_nonempty I with hempty | ⟨⟨a⟩⟩
    · rw [Subsingleton.elim x 0]
      exact Submodule.zero_mem _
    rw [← expand a x hx]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a,i),rfl⟩)

end HodgeConjecture.DiagonalWeights
