module

public import HodgeConjecture.Realization.Betti.Examples.ProjectiveLineAffine
public import HodgeConjecture.Realization.Betti.ProjectiveLineSquarePullback
public import Mathlib.Analysis.RCLike.Sqrt

@[expose] public section

/-!
# Actual finite point fibers and deck symmetry of the projective-line square

Finite fibers are the two actual square-root points, with repeated roots
removed by the finite-set structure. Infinity has its original singleton
fiber. Membership is proved equivalent to the original scheme-induced
continuous square equation. The actual affine deck map exchanges the
nonbranch roots and preserves the original square map itself.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.ProjectiveLineSquareFiber

open CategoryTheory ProjectiveLineComplexPoints

abbrev space : TopCat := TopCat.of Point
abbrev pointMap := ProjectiveLineSquarePullback.pointMap

theorem sqrt_square (a : ℂ) : Complex.sqrt a ^ 2 = a := by
  simpa only [Complex.sqrt] using Complex.cpow_ofNat_inv_pow a 2

theorem sqrt_ne_zero {a : ℂ} (ha : a ≠ 0) : Complex.sqrt a ≠ 0 := by
  intro h
  apply ha
  rw [← sqrt_square a, h, zero_pow two_ne_zero]

theorem roots_distinct {a : ℂ} (ha : a ≠ 0) : Complex.sqrt a ≠ -Complex.sqrt a := by
  intro h
  have hz : Complex.sqrt a = 0 := by
    have ht : (2 : ℂ) * Complex.sqrt a = 0 := by linear_combination h
    exact (mul_eq_zero.mp ht).resolve_left (by norm_num)
  exact sqrt_ne_zero ha hz

local instance : DecidableEq Point := Classical.decEq Point

/-- The actual point-space fiber, computed through its native compactification homeomorphism. -/
def fiber (p : Point) : Finset Point :=
  (onePointHomeomorph p).elim {infinity}
    (fun a ↦ {finite (Complex.sqrt a), finite (-Complex.sqrt a)})

@[simp]
theorem fiber_finite (a : ℂ) : fiber (finite a) =
    {finite (Complex.sqrt a), finite (-Complex.sqrt a)} := by
  rw [fiber, onePointHomeomorph_finite]
  rfl

@[simp]
theorem fiber_infinity : fiber infinity = {infinity} := by
  rw [fiber, onePointHomeomorph_infinity]
  rfl

@[simp]
theorem fiber_zero : fiber (finite 0) = {finite 0} := by
  rw [fiber_finite, Complex.sqrt_zero, neg_zero]
  simp

@[simp]
theorem pointMap_infinity : pointMap infinity = infinity := by
  change ProjectiveLineSquarePullback.pointSquare (reciprocal 0) = reciprocal 0
  rw [ProjectiveLineSquarePullback.pointSquare_reciprocal, zero_pow two_ne_zero]

/-- Every listed point, and only those points, satisfies the actual original square equation. -/
theorem mem_fiber_iff (x p : Point) : x ∈ fiber p ↔ pointMap x = p := by
  rcases finite_or_infinity p with ⟨a, rfl⟩ | rfl
  · rcases finite_or_infinity x with ⟨z, rfl⟩ | rfl
    · rw [fiber_finite, ProjectiveLineSquarePullback.pointMap_finite]
      simp only [Finset.mem_insert, Finset.mem_singleton, finite_injective.eq_iff]
      exact (sq_eq_sq_iff_eq_or_eq_neg).symm.trans (by rw [sqrt_square])
    · rw [fiber_finite, pointMap_infinity]
      simp only [Finset.mem_insert, Finset.mem_singleton,
        (finite_ne_infinity (Complex.sqrt a)).symm,
        (finite_ne_infinity (-Complex.sqrt a)).symm, (finite_ne_infinity a).symm,
        false_or]
  · rcases finite_or_infinity x with ⟨z, rfl⟩ | rfl
    · rw [fiber_infinity, Finset.mem_singleton, ProjectiveLineSquarePullback.pointMap_finite]
      simp only [finite_ne_infinity]
    · rw [fiber_infinity, Finset.mem_singleton, pointMap_infinity]

theorem mem_fiber (p x : Point) : x ∈ fiber p ↔ pointMap x = p := mem_fiber_iff x p

theorem fiber_preimage (p : Point) :
    (fiber p : Set Point) = pointMap ⁻¹' ({p} : Set Point) := by
  ext x
  exact mem_fiber_iff x p

theorem fiber_nonempty (p : Point) : (fiber p).Nonempty := by
  rcases finite_or_infinity p with ⟨a, rfl⟩ | rfl
  · rw [fiber_finite]
    exact ⟨_, Finset.mem_insert_self _ _⟩
  · rw [fiber_infinity]
    exact Finset.singleton_nonempty _

theorem fiber_card_finite {a : ℂ} (ha : a ≠ 0) : (fiber (finite a)).card = 2 := by
  rw [fiber_finite]
  exact Finset.card_pair (fun h ↦ roots_distinct ha (finite_injective h))

@[simp]
theorem fiber_card_zero : (fiber (finite 0)).card = 1 := by rw [fiber_zero]; rfl

@[simp]
theorem fiber_card_infinity : (fiber infinity).card = 1 := by rw [fiber_infinity]; rfl

def negativeUnit : ℂˣ := Units.mk0 (-1 : ℂ) (by norm_num)

/-- The actual affine deck homeomorphism of the original native point space. -/
def deckHomeomorph : Point ≃ₜ Point := ProjectiveLineAffine.affineHomeomorph 0 negativeUnit

def deckMap : space ⟶ space := ProjectiveLineAffine.affineMap 0 negativeUnit

@[simp]
theorem deckMap_finite (z : ℂ) : deckMap (finite z) = finite (-z) := by
  rw [deckMap, ProjectiveLineAffine.affineMap_finite]
  simp only [negativeUnit, Units.val_mk0, zero_add, neg_one_mul]

@[simp]
theorem deckMap_infinity : deckMap infinity = infinity :=
  ProjectiveLineAffine.affineMap_infinity 0 negativeUnit

theorem deck_involutive : Function.Involutive deckMap := by
  intro p
  rcases finite_or_infinity p with ⟨a, rfl⟩ | rfl
  · rw [deckMap_finite, deckMap_finite, neg_neg]
  · rw [deckMap_infinity, deckMap_infinity]

/-- The original square map is unchanged after the actual affine deck map. -/
theorem deck_square : deckMap ≫ pointMap = pointMap := by
  ext p : 1
  rcases finite_or_infinity p with ⟨a, rfl⟩ | rfl
  · change pointMap (deckMap (finite a)) = pointMap (finite a)
    rw [deckMap_finite, ProjectiveLineSquarePullback.pointMap_finite,
      ProjectiveLineSquarePullback.pointMap_finite, neg_sq]
  · change pointMap (deckMap infinity) = pointMap infinity
    rw [deckMap_infinity]

theorem deck_mem_fiber_iff (p x : Point) : deckMap x ∈ fiber p ↔ x ∈ fiber p := by
  rw [mem_fiber_iff, mem_fiber_iff]
  exact Iff.of_eq (congrArg (fun f ↦ f x = p) deck_square)

theorem deck_preimage_fiber (p : Point) :
    deckMap ⁻¹' (fiber p : Set Point) = (fiber p : Set Point) := by
  ext x
  exact deck_mem_fiber_iff p x

/-- The permutation retains the actual global deck map on each fiber point. -/
def deckPermutation (p : Point) : ↥(fiber p : Set Point) ≃ ↥(fiber p : Set Point) where
  toFun x := ⟨deckMap x.val, (deck_mem_fiber_iff p x.val).mpr x.property⟩
  invFun x := ⟨deckMap x.val, (deck_mem_fiber_iff p x.val).mpr x.property⟩
  left_inv x := Subtype.ext (deck_involutive x.val)
  right_inv x := Subtype.ext (deck_involutive x.val)

def deckFiberMap (p : Point) : C(↥(fiber p : Set Point), ↥(fiber p : Set Point)) :=
  ⟨deckPermutation p,
    (deckMap.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem deckFiberMap_coe (p : Point) (x : ↥(fiber p : Set Point)) :
    (deckFiberMap p x : Point) = deckMap x.val := rfl

theorem deck_positive_root (a : ℂ) :
    deckMap (finite (Complex.sqrt a)) = finite (-Complex.sqrt a) := deckMap_finite _

theorem deck_negative_root (a : ℂ) :
    deckMap (finite (-Complex.sqrt a)) = finite (Complex.sqrt a) := by
  rw [deckMap_finite, neg_neg]

theorem deck_cohomologyPullback (n : ℕ) :
    SingularCochains.cohomologyPullback deckMap n = 𝟙 _ :=
  ProjectiveLineAffine.cohomologyPullback_affine 0 negativeUnit n

end HodgeConjecture.ProjectiveLineSquareFiber

end
