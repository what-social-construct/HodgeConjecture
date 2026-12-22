module

public import HodgeConjecture.Cycles.ChowLocalization

@[expose] public section

/-!
# Chow groups of complementary open subschemes

The open inclusions are closed immersions because their images are complementary.
The open and closed restricted dimension functions agree definitionally. A single
coefficient calculation splits localization on the original Chow quotients.
The product of two modules represents their finite direct sum.
-/

set_option autoImplicit false

noncomputable section

namespace HodgeConjecture.ClopenChow

open AlgebraicGeometry CategoryTheory SchemeCycles

universe u v

variable {U V Y : Scheme.{u}} (δ : DimensionFunction Y)
  (i : U ⟶ Y) (j : V ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
  (h : Set.range i.base = (Set.range j.base)ᶜ) (n : ℤ)

omit [IsOpenImmersion i] [IsOpenImmersion j] in
include h in
theorem complementary_symm : Set.range j.base = (Set.range i.base)ᶜ := by
  rw [h, compl_compl]

include h in
/-- This uses the given open subscheme, retaining any nilpotent structure. -/
theorem isClosedImmersion : IsClosedImmersion i := by
  apply IsClosedImmersion.of_isPreimmersion
  rw [h]
  exact j.isOpenEmbedding.isOpen_range.isClosed_compl

/-- Restriction after closed pushforward, before grading or quotienting. -/
theorem restriction_push_self (R : Type v) [Semiring R] [IsClosedImmersion i]
    (c : Cycles U R) :
    openRestriction R i (closedImmersionPushforward R i c) = c := by
  ext W
  have he : openClosureSubscheme i W = closedImageSubscheme i W := by
    rw [openClosureSubscheme, ← ambientGenericPoint_closedImageSubscheme i W,
      pointSupport_ambientGenericPoint]
  rw [openRestriction_apply, he, closedImmersionPushforward_apply_image]

/-- The two localization sequences and their sections determine both inverses. -/
def splitOfExact {R A B C : Type*} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C]
    (r : C →ₗ[R] A) (s : C →ₗ[R] B) (p : A →ₗ[R] C) (q : B →ₗ[R] C)
    (hp : LinearMap.range p = LinearMap.ker s) (hq : LinearMap.range q = LinearMap.ker r)
    (hr : ∀ a, r (p a) = a) (hs : ∀ b, s (q b) = b) : C ≃ₗ[R] A × B := by
  have hsp (a : A) : s (p a) = 0 := by
    rw [← LinearMap.mem_ker, ← hp]
    exact ⟨a, rfl⟩
  have hrq (b : B) : r (q b) = 0 := by
    rw [← LinearMap.mem_ker, ← hq]
    exact ⟨b, rfl⟩
  refine LinearEquiv.ofLinearMap (r.prod s) (p.coprod q) ?_ ?_
  · apply LinearMap.ext
    rintro ⟨a, b⟩
    change (r (p a + q b), s (p a + q b)) = (a, b)
    rw [map_add, map_add, hr, hs, hsp, hrq, add_zero, zero_add]
  · apply LinearMap.ext
    intro c
    have hc : c - q (s c) ∈ LinearMap.range p := by
      rw [hp, LinearMap.mem_ker, map_sub, hs, sub_self]
    obtain ⟨a, ha⟩ := hc
    have he := congrArg r ha
    rw [hr, map_sub, hrq, sub_zero] at he
    subst a
    exact eq_sub_iff_add_eq.mp ha

variable [IsNoetherian Y]

/-- Closed pushforward written with the grading used by open restriction. -/
abbrev chowPush [IsClosedImmersion i] :
    letI := openImmersion_isNoetherian i
    ChowGroup (δ.comapOpenImmersion i) n →ₗ[ℤ] ChowGroup δ n :=
  letI := openImmersion_isNoetherian i
  chowClosedImmersionPushforward (δ.comapOpenImmersion i) δ i
    (fun W ↦ (supportDegree_comapClosedImmersion δ i W).symm) n

/-- The same geometric pushforward on the rational quotient. -/
abbrev rationalChowPush [IsClosedImmersion i] :
    letI := openImmersion_isNoetherian i
    RationalChowGroup (δ.comapOpenImmersion i) n →ₗ[ℚ] RationalChowGroup δ n :=
  letI := openImmersion_isNoetherian i
  rationalChowClosedImmersionPushforward (δ.comapOpenImmersion i) δ i
    (fun W ↦ (supportDegree_comapClosedImmersion δ i W).symm) n

@[simp]
theorem chowRestriction_push_self [IsClosedImmersion i] :
    letI := openImmersion_isNoetherian i
    ∀ x, chowOpenRestriction δ i n (chowPush δ i n x) = x := by
  have := openImmersion_isNoetherian i
  intro x
  obtain ⟨c, rfl⟩ := classMap_surjective _ n x
  apply congrArg (classMap _ n)
  exact Subtype.ext (restriction_push_self i ℤ c.val)

@[simp]
theorem rationalChowRestriction_push_self [IsClosedImmersion i] :
    letI := openImmersion_isNoetherian i
    ∀ x, rationalChowOpenRestriction δ i n (rationalChowPush δ i n x) = x := by
  have := openImmersion_isNoetherian i
  intro x
  obtain ⟨c, rfl⟩ := rationalClassMap_surjective _ n x
  apply congrArg (rationalClassMap _ n)
  exact Subtype.ext (restriction_push_self i ℚ c.val)

/-- Integral Chow decomposition in each dimension-function degree. -/
def chowEquiv :
    letI := openImmersion_isNoetherian i
    letI := openImmersion_isNoetherian j
    ChowGroup δ n ≃ₗ[ℤ]
      ChowGroup (δ.comapOpenImmersion i) n × ChowGroup (δ.comapOpenImmersion j) n := by
  letI := isClosedImmersion i j h
  letI := isClosedImmersion j i (complementary_symm i j h)
  exact splitOfExact (chowOpenRestriction δ i n) (chowOpenRestriction δ j n)
    (chowPush δ i n) (chowPush δ j n)
    (range_chowClosedPushforward_eq_ker_chowOpenRestriction δ i j h n)
    (range_chowClosedPushforward_eq_ker_chowOpenRestriction δ j i (complementary_symm i j h) n)
    (chowRestriction_push_self δ i n) (chowRestriction_push_self δ j n)

/-- Rational Chow decomposition, using the rational localization sequence directly. -/
def rationalChowEquiv :
    letI := openImmersion_isNoetherian i
    letI := openImmersion_isNoetherian j
    RationalChowGroup δ n ≃ₗ[ℚ]
      RationalChowGroup (δ.comapOpenImmersion i) n ×
        RationalChowGroup (δ.comapOpenImmersion j) n := by
  letI := isClosedImmersion i j h
  letI := isClosedImmersion j i (complementary_symm i j h)
  exact splitOfExact (rationalChowOpenRestriction δ i n) (rationalChowOpenRestriction δ j n)
    (rationalChowPush δ i n) (rationalChowPush δ j n)
    (range_rationalChowClosedPushforward_eq_ker_rationalChowOpenRestriction δ i j h n)
    (range_rationalChowClosedPushforward_eq_ker_rationalChowOpenRestriction δ j i
      (complementary_symm i j h) n)
    (rationalChowRestriction_push_self δ i n) (rationalChowRestriction_push_self δ j n)

theorem chowEquiv_apply (z : ChowGroup δ n) :
    chowEquiv δ i j h n z = (chowOpenRestriction δ i n z, chowOpenRestriction δ j n z) := rfl

theorem rationalChowEquiv_apply (z : RationalChowGroup δ n) :
    rationalChowEquiv δ i j h n z =
      (rationalChowOpenRestriction δ i n z, rationalChowOpenRestriction δ j n z) := rfl

include h in
/-- Rational equivalence of integral cycles can be tested on the two open subschemes. -/
theorem rationallyEquivalent_iff (c d : cyclesOfDegree ℤ δ n) :
    letI := openImmersion_isNoetherian i
    letI := openImmersion_isNoetherian j
    RationallyEquivalent δ n c d ↔
      RationallyEquivalent (δ.comapOpenImmersion i) n
          (gradedOpenRestriction ℤ δ i n c) (gradedOpenRestriction ℤ δ i n d) ∧
      RationallyEquivalent (δ.comapOpenImmersion j) n
          (gradedOpenRestriction ℤ δ j n c) (gradedOpenRestriction ℤ δ j n d) := by
  have := openImmersion_isNoetherian i
  have := openImmersion_isNoetherian j
  rw [← classMap_eq_iff, ← classMap_eq_iff, ← classMap_eq_iff,
    ← (chowEquiv δ i j h n).injective.eq_iff]
  exact Prod.ext_iff

include h in
/-- The rational relation span is detected componentwise as well. -/
theorem mem_rationalPrincipalRelations_iff (c : cyclesOfDegree ℚ δ n) :
    letI := openImmersion_isNoetherian i
    letI := openImmersion_isNoetherian j
    c ∈ rationalPrincipalRelations δ n ↔
      gradedOpenRestriction ℚ δ i n c ∈ rationalPrincipalRelations (δ.comapOpenImmersion i) n ∧
      gradedOpenRestriction ℚ δ j n c ∈ rationalPrincipalRelations (δ.comapOpenImmersion j) n := by
  have := openImmersion_isNoetherian i
  have := openImmersion_isNoetherian j
  rw [← rationalClassMap_eq_zero_iff, ← rationalClassMap_eq_zero_iff,
    ← rationalClassMap_eq_zero_iff, ← (rationalChowEquiv δ i j h n).injective.eq_iff, map_zero]
  exact Prod.ext_iff

/-- The two splittings commute with change of coefficients. -/
theorem rationalChowEquiv_rationalize (z : ChowGroup δ n) :
    letI := openImmersion_isNoetherian i
    letI := openImmersion_isNoetherian j
    rationalChowEquiv δ i j h n (chowRationalize δ n z) =
      (chowRationalize (δ.comapOpenImmersion i) n (chowEquiv δ i j h n z).1,
       chowRationalize (δ.comapOpenImmersion j) n (chowEquiv δ i j h n z).2) :=
  Prod.ext (rationalChowOpenRestriction_chowRationalize δ i n z)
    (rationalChowOpenRestriction_chowRationalize δ j n z)

section Closed

variable [IsClosedImmersion i] [IsClosedImmersion j]

theorem chowEquiv_symm_apply :
    ∀ z, (chowEquiv δ i j h n).symm z = chowPush δ i n z.1 + chowPush δ j n z.2 :=
  fun _ ↦ rfl

theorem rationalChowEquiv_symm_apply :
    ∀ z, (rationalChowEquiv δ i j h n).symm z =
      rationalChowPush δ i n z.1 + rationalChowPush δ j n z.2 :=
  fun _ ↦ rfl

include h in
/-- Both cross terms vanish, with their actual (possibly different) sources. -/
theorem chowRestriction_push_cross :
    (chowOpenRestriction δ i n).comp (chowPush δ j n) = 0 ∧
    (chowOpenRestriction δ j n).comp (chowPush δ i n) = 0 :=
  ⟨LinearMap.range_le_ker_iff.mp
      (range_chowClosedPushforward_eq_ker_chowOpenRestriction δ j i
        (complementary_symm i j h) n).le,
    LinearMap.range_le_ker_iff.mp
      (range_chowClosedPushforward_eq_ker_chowOpenRestriction δ i j h n).le⟩

include h in
theorem rationalChowRestriction_push_cross :
    (rationalChowOpenRestriction δ i n).comp (rationalChowPush δ j n) = 0 ∧
    (rationalChowOpenRestriction δ j n).comp (rationalChowPush δ i n) = 0 :=
  ⟨LinearMap.range_le_ker_iff.mp
      (range_rationalChowClosedPushforward_eq_ker_rationalChowOpenRestriction δ j i
        (complementary_symm i j h) n).le,
    LinearMap.range_le_ker_iff.mp
      (range_rationalChowClosedPushforward_eq_ker_rationalChowOpenRestriction δ i j h n).le⟩

/-- Extend the restriction to a single component by zero. -/
def chowProjector : Module.End ℤ (ChowGroup δ n) :=
  (chowPush δ i n).comp (chowOpenRestriction δ i n)

def rationalChowProjector : Module.End ℚ (RationalChowGroup δ n) :=
  (rationalChowPush δ i n).comp (rationalChowOpenRestriction δ i n)

theorem chowProjector_idempotent : IsIdempotentElem (chowProjector δ i n) := by
  apply LinearMap.ext
  intro z
  exact congrArg (chowPush δ i n) (chowRestriction_push_self δ i n (chowOpenRestriction δ i n z))

theorem rationalChowProjector_idempotent : IsIdempotentElem (rationalChowProjector δ i n) := by
  apply LinearMap.ext
  intro z
  exact congrArg (rationalChowPush δ i n)
    (rationalChowRestriction_push_self δ i n (rationalChowOpenRestriction δ i n z))

include h in
theorem chowProjector_add : chowProjector δ i n + chowProjector δ j n = 1 :=
  LinearMap.ext (chowEquiv δ i j h n).symm_apply_apply

include h in
theorem rationalChowProjector_add :
    rationalChowProjector δ i n + rationalChowProjector δ j n = 1 :=
  LinearMap.ext (rationalChowEquiv δ i j h n).symm_apply_apply

include h in
theorem chowProjector_mul : chowProjector δ i n * chowProjector δ j n = 0 := by
  apply LinearMap.ext
  intro z
  change chowPush δ i n (((chowOpenRestriction δ i n).comp (chowPush δ j n))
    (chowOpenRestriction δ j n z)) = 0
  rw [(chowRestriction_push_cross δ i j h n).1, LinearMap.zero_apply, map_zero]

include h in
theorem rationalChowProjector_mul :
    rationalChowProjector δ i n * rationalChowProjector δ j n = 0 := by
  apply LinearMap.ext
  intro z
  change rationalChowPush δ i n (((rationalChowOpenRestriction δ i n).comp (rationalChowPush δ j n))
    (rationalChowOpenRestriction δ j n z)) = 0
  rw [(rationalChowRestriction_push_cross δ i j h n).1, LinearMap.zero_apply, map_zero]

end Closed

/-- An empty component contributes the zero group in every degree. -/
theorem chowGroup_subsingleton [IsEmpty Y] : Subsingleton (ChowGroup δ n) := by
  have : Subsingleton (cyclesOfDegree ℤ δ n) := by
    constructor
    intro a b
    apply Subtype.ext
    ext W
    exact isEmptyElim (ambientGenericPoint W)
  exact (classMap_surjective δ n).subsingleton

theorem rationalChowGroup_subsingleton [IsEmpty Y] :
    Subsingleton (RationalChowGroup δ n) := by
  have : Subsingleton (cyclesOfDegree ℚ δ n) := by
    constructor
    intro a b
    apply Subtype.ext
    ext W
    exact isEmptyElim (ambientGenericPoint W)
  exact (rationalClassMap_surjective δ n).subsingleton

end HodgeConjecture.ClopenChow

end
