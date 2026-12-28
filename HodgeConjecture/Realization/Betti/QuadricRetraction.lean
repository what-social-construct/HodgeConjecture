module

public import HodgeConjecture.Realization.Betti.QuadricRulingPush
public import HodgeConjecture.Realization.CycleOperators
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# A coordinate retraction of the smooth quadric

The scheme endomorphism (x,y) ↦ (x,0) acts by actual pullback on H².
On divisor Chow we take the corresponding coordinate projection in the
proved ruling basis. Lifting through the two chosen zero fibers gives an
idempotent on raw rational cycles. This lift is a choice of representatives.
No general intersection product or pullback of cycles is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricRetraction

open AlgebraicGeometry CategoryTheory SchemeCycles
open ProjectiveLineProductBetti ProjectiveLineProductSpanning
open ProjectiveLineProductChow ProjectiveLineProductChowFiberRealization
open ProjectiveLineProductGraph QuadricRulingPush

local notation "q" => rationalClassMap (dimensionFunction ℂ) 1

/-- Project to the first line, then set the second coordinate to zero. -/
def r : projectiveLineProduct ℂ ⟶ projectiveLineProduct ℂ :=
  projectiveLineProductFst ℂ ≫ projectiveLineProductZeroSecond ℂ

theorem r_over : r ≫ projectiveLineProductStructureMorphism ℂ =
    projectiveLineProductStructureMorphism ℂ := by
  rw [r, Category.assoc, zeroSecond_over]

theorem r_comp : r ≫ r = r := by
  rw [r, Category.assoc, ← Category.assoc (projectiveLineProductZeroSecond ℂ),
    projectiveLineProductZeroSecond_fst, Category.id_comp]

/-- The pullback along the scheme retraction, on rational singular H². -/
def betti : Module.End ℚ ProductH2 := (SchemeBetti.pullback r r_over 2).hom

theorem betti_apply (z : ProductH2) :
    betti z = SchemeBetti.pullback (projectiveLineProductFst ℂ)
      (projectiveLineProductFst_comp_structureMorphism ℂ) 2 (firstProbe z) := by
  exact congrArg (fun f : ProductH2 ⟶ ProductH2 ↦ f z)
    (SchemeBetti.pullback_comp (projectiveLineProductFst ℂ)
      (projectiveLineProductFst_comp_structureMorphism ℂ)
      (projectiveLineProductZeroSecond ℂ) zeroSecond_over 2)

theorem betti_first : betti firstClass = firstClass := by
  rw [betti_apply, firstProbe_firstClass]
  rfl

theorem betti_second : betti secondClass = 0 := by
  rw [betti_apply, firstProbe_secondClass, map_zero]

theorem betti_idempotent (z : ProductH2) : betti (betti z) = betti z := by
  obtain ⟨a,b,rfl⟩ := classes_span z
  simp only [map_add, map_smul, betti_first, betti_second, smul_zero, add_zero]

/-- Divisor Chow coordinates computed independently of Betti cohomology. -/
def firstCoordinates : Chow →ₗ[ℚ] ℚ × ℚ :=
  ((LinearMap.fst ℚ ℚ ℚ).comp (fiberChowEquiv fiberChowSection_injective).symm.toLinearMap).prod 0

theorem firstCoordinates_section (a b : ℚ) :
    firstCoordinates (fiberChowSection (a,b)) = (a,0) := by
  let e := fiberChowEquiv fiberChowSection_injective
  change ((e.symm (e (a,b))).1, (0 : ℚ)) = (a,0)
  rw [LinearEquiv.symm_apply_apply]

def chow : Module.End ℚ Chow := fiberChowSection.comp firstCoordinates

theorem chow_section (a b : ℚ) :
    chow (fiberChowSection (a,b)) = fiberChowSection (a,0) := by
  rw [chow, LinearMap.comp_apply, firstCoordinates_section]

theorem chow_idempotent (c : Chow) : chow (chow c) = chow c := by
  obtain ⟨⟨a,b⟩,rfl⟩ := fiberChowSection_surjective c
  rw [chow_section, chow_section]

theorem realize_chow (c : Chow) :
    ordinaryChowCycleClass (chow c) = betti (ordinaryChowCycleClass c) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := fiberChowSection_surjective c
  rw [chow_section, ordinaryChowCycleClass, fiberBettiRealization_section,
    fiberBettiRealization_section]
  change (a • firstClass + (0 : ℚ) • secondClass) = betti (a • firstClass + b • secondClass)
  rw [map_add, map_smul, map_smul, betti_first, betti_second, zero_smul, smul_zero]

/-- Use the first zero fiber to represent the projected Chow class. -/
def raw : Module.End ℚ RulingCycles := cycleSection.comp (firstCoordinates.comp q)

theorem raw_section (a b : ℚ) :
    raw (cycleSection (a,b)) = cycleSection (a,0) := by
  rw [raw, LinearMap.comp_apply, LinearMap.comp_apply, class_cycleSection, firstCoordinates_section]

theorem class_raw (z : RulingCycles) : q (raw z) = chow (q z) :=
  class_cycleSection (firstCoordinates (q z))

theorem raw_idempotent (z : RulingCycles) : raw (raw z) = raw z := by
  change raw (cycleSection ((firstCoordinates (q z)).1,0)) =
    cycleSection ((firstCoordinates (q z)).1,0)
  exact raw_section _ _

def projector : CycleOperators.actions q ordinaryChowCycleClass :=
  ⟨(raw, chow, betti), class_raw, realize_chow⟩

theorem projector_idempotent : IsIdempotentElem projector := by
  apply Subtype.ext
  exact Prod.ext (LinearMap.ext raw_idempotent)
    (Prod.ext (LinearMap.ext chow_idempotent) (LinearMap.ext betti_idempotent))

/-- Reflect in the first ruling, simultaneously on all three spaces. -/
def flip : CycleOperators.actions q ordinaryChowCycleClass :=
  1 + (-2 : ℚ) • projector

private theorem reflect_involutive {M : Type*} [AddCommGroup M] [Module ℚ M]
    (P : Module.End ℚ M) (hp : ∀ x, P (P x) = P x) :
    Function.Involutive (1 + (-2 : ℚ) • P : Module.End ℚ M) := by
  intro x
  change x + (-2 : ℚ) • P x + (-2 : ℚ) • P (x + (-2 : ℚ) • P x) = x
  rw [map_add, map_smul, hp x]
  module

theorem flip_sq : flip ^ 2 = 1 :=
  CycleOperators.sq_eq_one _ (reflect_involutive raw raw_idempotent)
    (reflect_involutive chow chow_idempotent) (reflect_involutive betti betti_idempotent)

theorem flip_apply (z : ProductH2) : flip.val.2.2 z = z - (2 : ℚ) • betti z := by
  change z + (-2 : ℚ) • betti z = _
  rw [neg_smul, sub_eq_add_neg]

theorem flip_first : flip.val.2.2 firstClass = -firstClass := by
  rw [flip_apply, betti_first]
  module

theorem flip_second : flip.val.2.2 secondClass = secondClass := by
  rw [flip_apply, betti_second, smul_zero, sub_zero]

theorem flip_nonscalar (a : ℚ) : flip.val.2.2 ≠ a • (1 : Module.End ℚ ProductH2) := by
  intro h
  have h₁ := congrArg (fun z ↦ lineCoordinate (firstProbe z)) flip_first
  have h₂ := congrArg (fun z ↦ lineCoordinate (secondProbe z)) flip_second
  simp only [h, LinearMap.smul_apply, Module.End.one_apply, map_smul, map_neg,
    firstProbe_firstClass, secondProbe_secondClass, lineCoordinate_generator,
    smul_eq_mul, mul_one] at h₁ h₂
  norm_num [h₂] at h₁

end HodgeConjecture.QuadricRetraction
