module

public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-!
# Dehomogenization at a degree-one monomial

On the degree-zero localization at a monomial Xˢ of degree one, every
homogeneous element y of degree n has a canonical image y/(Xˢ)^n.
This defines a surjective ring map. Any ring map sending Xˢ to one
descends uniquely to this chart. No domain assumption is required.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.MonomialChart

open HomogeneousLocalization AddMonoidAlgebra

section Graded

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {f : A} (hf : f ∈ 𝒜 1)

def divide (n : ℕ) : (𝒜 n) →+ Away 𝒜 f where
  toFun x := Away.mk 𝒜 hf n x (by simp)
  map_zero' := by
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk, HomogeneousLocalization.val_zero]
    exact Localization.mk_zero _
  map_add' x y := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_add, Away.val_mk, Away.val_mk, Away.val_mk]
    exact (Localization.add_mk_self _ _ _).symm

theorem divide_one :
    divide 𝒜 hf 0 (GradedMonoid.GOne.one (A := fun n ↦ ↥(𝒜 n))) = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_one]
  change Localization.mk (1 : A) (⟨f ^ 0, 0, rfl⟩ : Submonoid.powers f) = 1
  exact (congrArg (Localization.mk (1 : A)) (Subtype.ext (pow_zero f))).trans Localization.mk_one

theorem divide_mul {i j : ℕ} (x : 𝒜 i) (y : 𝒜 j) :
    divide 𝒜 hf (i+j) (GradedMonoid.GMul.mul (A := fun n ↦ ↥(𝒜 n)) (i := i) (j := j) x y) =
      divide 𝒜 hf i x * divide 𝒜 hf j y := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul]
  change Localization.mk (x.val * y.val) (⟨f ^ (i+j), i+j, rfl⟩ : Submonoid.powers f) =
    Localization.mk x.val (⟨f ^ i, i, rfl⟩ : Submonoid.powers f) *
      Localization.mk y.val (⟨f ^ j, j, rfl⟩ : Submonoid.powers f)
  rw [Localization.mk_mul]
  exact congrArg (Localization.mk (x.val * y.val)) (Subtype.ext (pow_add f i j))

/-- Normalize homogeneous elements by a degree-one denominator. -/
def dehomogenize : A →+* Away 𝒜 f :=
  (DirectSum.toSemiring (A := fun n ↦ ↥(𝒜 n)) (divide 𝒜 hf) (divide_one 𝒜 hf)
    (divide_mul 𝒜 hf)).comp
    (DirectSum.decomposeRingEquiv 𝒜).toRingHom

theorem dehomogenize_of_mem {n : ℕ} {x : A} (hx : x ∈ 𝒜 n) :
    dehomogenize 𝒜 hf x = Away.mk 𝒜 hf n x (by simpa using hx) := by
  change DirectSum.toSemiring (A := fun n ↦ ↥(𝒜 n)) (divide 𝒜 hf) (divide_one 𝒜 hf)
    (divide_mul 𝒜 hf) (DirectSum.decompose 𝒜 x) = _
  rw [DirectSum.decompose_of_mem _ hx, DirectSum.toSemiring_of]
  rfl

theorem dehomogenize_surjective : Function.Surjective (dehomogenize 𝒜 hf) := by
  intro y
  obtain ⟨n,x,hx,rfl⟩ := Away.mk_surjective 𝒜 hf y
  have hx' : x ∈ 𝒜 n := by simpa using hx
  exact ⟨x, dehomogenize_of_mem 𝒜 hf hx'⟩

theorem dehomogenize_self : dehomogenize 𝒜 hf f = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [dehomogenize_of_mem 𝒜 hf hf, Away.val_mk, HomogeneousLocalization.val_one]
  have he : (⟨f ^ 1, 1, rfl⟩ : Submonoid.powers f) = ⟨f, 1, pow_one f⟩ :=
    Subtype.ext (pow_one f)
  rw [he]
  exact Localization.mk_self (⟨f, 1, pow_one f⟩ : Submonoid.powers f)

end Graded

section Evaluation

variable {A B σ : Type*} [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (f : A) (hf : f ∈ 𝒜 1) (φ : A →+* B) (hφ : φ f = 1)

/-- Evaluate the degree-zero localization by sending the denominator to one. -/
def evaluateAway : Away 𝒜 f →+* B :=
  (Localization.awayLift φ f (hφ.symm ▸ isUnit_one)).comp
    (algebraMap (Away 𝒜 f) (Localization.Away f))

theorem evaluateAway_mk (n : ℕ) (x : A) (hx : x ∈ 𝒜 (n • 1)) :
    evaluateAway 𝒜 f φ hφ (Away.mk 𝒜 hf n x hx) = φ x := by
  have hv : φ f * 1 = 1 := by rw [hφ,mul_one]
  simp only [evaluateAway, RingHom.coe_comp, Function.comp_apply,
    HomogeneousLocalization.algebraMap_apply, Away.val_mk]
  rw [Localization.awayLift_mk (hv := hv), one_pow, mul_one]

end Evaluation

universe u v

variable {M : Type u} [AddCommMonoid M] (d : M →+ ℕ) (R : Type u) [CommRing R]
    (s : M) (hs : d s = 1)

abbrev grades := AddMonoidAlgebra.gradeBy R d

abbrev chart := Away (grades d R) (single s 1)

include hs in
theorem coordinate_mem : single s (1 : R) ∈ grades d R 1 :=
  hs ▸ single_mem_gradeBy d s (1 : R)

/-- Dehomogenize the entire monoid ring by the monomial indexed by s. -/
def normalize : AddMonoidAlgebra R M →+* chart d R s :=
  dehomogenize (grades d R) (coordinate_mem d R s hs)

theorem normalize_single (m : M) (r : R) :
    normalize d R s hs (single m r) =
      Away.mk (grades d R) (coordinate_mem d R s hs) (d m) (single m r)
        (by simpa using single_mem_gradeBy d m r) :=
  dehomogenize_of_mem (grades d R) (coordinate_mem d R s hs) (single_mem_gradeBy d m r)

theorem normalize_coordinate : normalize d R s hs (single s 1) = 1 :=
  dehomogenize_self (grades d R) (coordinate_mem d R s hs)

theorem normalize_surjective : Function.Surjective (normalize d R s hs) :=
  dehomogenize_surjective (grades d R) (coordinate_mem d R s hs)

variable {B : Type v} [CommRing B] (h : AddMonoidAlgebra R M →+* B) (hh : h (single s 1) = 1)

/-- Descend a homomorphism sending the chart coordinate to one. -/
def lift : chart d R s →+* B :=
  evaluateAway (grades d R) (single s 1) h hh

theorem lift_mk (n : ℕ) (x : AddMonoidAlgebra R M) (hx : x ∈ grades d R (n • 1)) :
    lift d R s h hh (Away.mk (grades d R) (coordinate_mem d R s hs) n x hx) = h x :=
  evaluateAway_mk (grades d R) (single s 1) (coordinate_mem d R s hs) h hh n x hx

theorem lift_normalize (x : AddMonoidAlgebra R M) :
    lift d R s h hh (normalize d R s hs x) = h x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]
  | single m r => rw [normalize_single, lift_mk d R s hs h hh]

theorem lift_comp_normalize :
    (lift d R s h hh).comp (normalize d R s hs) = h :=
  RingHom.ext (lift_normalize d R s hs h hh)

theorem lift_unique (g : chart d R s →+* B) (hg : g.comp (normalize d R s hs) = h) :
    g = lift d R s h hh := by
  apply RingHom.ext
  intro y
  obtain ⟨x,rfl⟩ := normalize_surjective d R s hs y
  rw [lift_normalize]
  exact DFunLike.congr_fun hg x

/-- Two maps out of the chart agree if they agree on normalized monomials. -/
theorem hom_ext {g g' : chart d R s →+* B}
    (he : ∀ (m : M) (r : R), g (normalize d R s hs (single m r)) =
      g' (normalize d R s hs (single m r))) : g = g' := by
  apply RingHom.ext
  intro y
  obtain ⟨x,rfl⟩ := normalize_surjective d R s hs y
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | single m r => exact he m r

end HodgeConjecture.MonomialChart

end
