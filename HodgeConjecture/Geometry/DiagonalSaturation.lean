module

public import HodgeConjecture.Geometry.DiagonalToric
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Saturation of the diagonal weight semigroup

For a nonempty set of labels, the monomials of degree d are indexed
by integral vectors with total sum zero and sum at least −d on every
subset of the labels. Taking the slacks in these inequalities embeds
the semigroup into a free commutative monoid. Nonnegative differences
of two such slack vectors again come from the semigroup.
-/

@[expose] public section

set_option autoImplicit false

namespace HodgeConjecture.DiagonalToric

open ProjectiveToric DiagonalWeights

universe u

variable {I : Type u} [DecidableEq I]

private theorem sum_weight_on (s : Finset I) (i j : I) :
    ∑ a ∈ s, weight (i,j) a = (if j ∈ s then 1 else 0) - (if i ∈ s then 1 else 0) := by
  simp [weight, Pi.single_apply, Finset.sum_sub_distrib]

theorem slack_nonneg (m : semigroup (weight (I := I))) (s : Finset I) :
    0 ≤ (m.val.1 : ℤ) + ∑ a ∈ s, m.val.2 a := by
  rcases m with ⟨m,hm⟩
  change 0 ≤ (m.1 : ℤ) + ∑ a ∈ s, m.2 a
  change m ∈ AddSubmonoid.closure _ at hm
  induction hm using AddSubmonoid.closure_induction with
  | mem _ h =>
    obtain ⟨⟨i,j⟩,rfl⟩ := h
    change 0 ≤ ((1 : ℕ) : ℤ) + ∑ a ∈ s, weight (i,j) a
    rw [sum_weight_on]
    split_ifs <;> decide
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Prod.fst_add, Prod.snd_add, Nat.cast_add, Pi.add_apply,
      Finset.sum_add_distrib]
    omega

/-- Removing an arrow from a negative to a positive entry decreases
the required degree by one. For each subset, the initial bound can be
strengthened by inserting the source and removing the target. -/
private theorem slack_sub_weight {d : ℕ} {x : I → ℤ}
    (hs : ∀ s : Finset I, 0 ≤ ((d + 1 : ℕ) : ℤ) + ∑ a ∈ s, x a)
    {i j : I} (hi : x i < 0) (hj : 0 < x j) (s : Finset I) :
    0 ≤ (d : ℤ) + ∑ a ∈ s, (x - weight (i,j)) a := by
  have hij : i ≠ j := by intro h; subst j; omega
  have aux (t : Finset I) :
      0 ≤ (d : ℤ) + ∑ a ∈ t, x a + (if i ∈ t then 1 else 0) := by
    by_cases h : i ∈ t
    · rw [ite_eq_left h]
      specialize hs t
      omega
    · rw [ite_eq_right h]
      specialize hs (insert i t)
      rw [Finset.sum_insert h] at hs
      omega
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_weight_on]
  by_cases h : j ∈ s
  · rw [ite_eq_left h]
    specialize aux (s.erase j)
    have hiff : i ∈ s.erase j ↔ i ∈ s :=
      ⟨fun he ↦ (Finset.mem_erase.mp he).2, fun he ↦ Finset.mem_erase.mpr ⟨hij,he⟩⟩
    simp only [hiff] at aux
    have he := Finset.add_sum_erase s x h
    omega
  · rw [ite_eq_right h]
    specialize aux s
    omega

variable [Fintype I]

theorem sum_exponent_zero (m : semigroup (weight (I := I))) :
    ∑ a, m.val.2 a = 0 :=
  (mem_span_weight_iff _).mp (exponent I m).property

/-- Exact integral inequalities for membership, including all boundary
cases. A diagonal generator supplies any unused homogeneous degree. -/
theorem mem_semigroup_iff (b : I) (d : ℕ) (x : I → ℤ) :
    (d, x) ∈ semigroup (weight (I := I)) ↔
      ∑ a, x a = 0 ∧ ∀ s : Finset I, 0 ≤ (d : ℤ) + ∑ a ∈ s, x a := by
  constructor
  · exact fun h ↦ ⟨sum_exponent_zero ⟨(d,x),h⟩, slack_nonneg ⟨(d,x),h⟩⟩
  rintro ⟨hx,hs⟩
  induction d generalizing x with
  | zero =>
    have hn (i : I) : 0 ≤ x i := by simpa using hs {i}
    have he : x = 0 := funext fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hn i)).mp hx i (Finset.mem_univ _)
    subst x
    exact AddSubmonoid.zero_mem _
  | succ d ih =>
    by_cases h : x = 0
    · subst x
      have hm : (d, (0 : I → ℤ)) ∈ semigroup (weight (I := I)) :=
        ih _ (by simp) (by simp)
      have hb := (generator weight (b,b)).property
      change (1, weight (b,b)) ∈ semigroup weight at hb
      rw [weight_self] at hb
      simpa using (semigroup weight).add_mem hm hb
    have hn : ∃ i, x i < 0 := by
      by_contra! he
      exact h (funext fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ he a)).mp hx i (Finset.mem_univ _))
    have hp : ∃ j, 0 < x j := by
      by_contra! he
      exact h (funext fun j ↦
        (Finset.sum_eq_zero_iff_of_nonpos (fun a _ ↦ he a)).mp hx j (Finset.mem_univ _))
    obtain ⟨i,hi⟩ := hn
    obtain ⟨j,hj⟩ := hp
    have hx' : ∑ a, (x - weight (i,j)) a = 0 := by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, hx, sum_weight, sub_zero]
    have hm := ih _ hx' (slack_sub_weight hs hi hj)
    have hw : (1, weight (i,j)) ∈ semigroup weight := (generator weight (i,j)).property
    have hadd := (semigroup weight).add_mem hm hw
    change (d+1, x - weight (i,j) + weight (i,j)) ∈ semigroup weight at hadd
    rwa [sub_add_cancel] at hadd

/-- The coordinates record the slack of each subset inequality.
The empty subset recovers the degree. -/
def slackMap (I : Type u) [DecidableEq I] :
    semigroup (weight (I := I)) →+ (Finset I → ℕ) where
  toFun m s := ((m.val.1 : ℤ) + ∑ a ∈ s, m.val.2 a).toNat
  map_zero' := by funext s; simp
  map_add' m n := by
    funext s
    change (((m.val.1 + n.val.1 : ℕ) : ℤ) + ∑ a ∈ s, (m.val.2 + n.val.2) a).toNat =
      ((m.val.1 : ℤ) + ∑ a ∈ s, m.val.2 a).toNat +
        ((n.val.1 : ℤ) + ∑ a ∈ s, n.val.2 a).toNat
    simp only [Nat.cast_add, Pi.add_apply, Finset.sum_add_distrib]
    have hm := slack_nonneg m s
    have hn := slack_nonneg n s
    omega

omit [Fintype I] in
theorem slackMap_apply (m : semigroup (weight (I := I))) (s : Finset I) :
    (slackMap I m s : ℤ) = (m.val.1 : ℤ) + ∑ a ∈ s, m.val.2 a :=
  Int.toNat_of_nonneg (slack_nonneg m s)

theorem slackMap_injective (I : Type u) [DecidableEq I] :
    Function.Injective (slackMap I) := by
  intro m n he
  have h (s : Finset I) := congrArg (fun x : Finset I → ℕ ↦ (x s : ℤ)) he
  simp only [slackMap_apply] at h
  have hd : m.val.1 = n.val.1 := by simpa using h ∅
  refine Subtype.ext (Prod.ext hd ?_)
  exact funext fun i ↦ by simpa [hd] using h {i}

/-- Every nonnegative difference of two slack vectors is another slack
vector. Thus the monoid embedding is closed under divisibility. -/
theorem slackMap_saturated (b : I)
    (m n : semigroup (weight (I := I))) (z : Finset I → ℕ)
    (h : slackMap I m + z = slackMap I n) : z ∈ Set.range (slackMap I) := by
  have hz (s : Finset I) := congrArg (fun x : Finset I → ℕ ↦ (x s : ℤ)) h
  simp only [Pi.add_apply, Nat.cast_add, slackMap_apply] at hz
  have hd : m.val.1 ≤ n.val.1 := by
    have e := hz ∅
    rw [Finset.sum_empty, Finset.sum_empty] at e
    omega
  have hz' (s : Finset I) :
      ((n.val.1 - m.val.1 : ℕ) : ℤ) + ∑ a ∈ s, (n.val.2 - m.val.2) a = (z s : ℤ) := by
    rw [Nat.cast_sub hd]
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    specialize hz s
    omega
  have hm : (n.val.1 - m.val.1, n.val.2 - m.val.2) ∈ semigroup (weight (I := I)) := by
    apply (mem_semigroup_iff b _ _).mpr
    constructor
    · simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_exponent_zero, sub_zero]
    · intro s
      rw [hz']
      exact Nat.cast_nonneg _
  refine ⟨⟨_,hm⟩,?_⟩
  funext s
  exact Int.ofNat_injective ((slackMap_apply ⟨_,hm⟩ s).trans (hz' s))

end HodgeConjecture.DiagonalToric

end
