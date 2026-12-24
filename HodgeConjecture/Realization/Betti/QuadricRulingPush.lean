module

public import HodgeConjecture.Cycles.FiniteGrading
public import HodgeConjecture.Cycles.IsomorphismTransport
public import HodgeConjecture.Cycles.RationalChowPushforward
public import HodgeConjecture.Realization.Betti.QuadricReflection

/-!
# The geometric action of factor exchange on the ruling classes

Compute the scheme-theoretic images of the two fibers under the actual
product symmetry, then push their fundamental cycles forward. The induced
action on ordinary rational divisor Chow agrees with the earlier operator
defined by exchanging the two coordinates of the fiber presentation.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricRulingPush

open AlgebraicGeometry CategoryTheory SchemeCycles
open ProjectiveLineProductFibers ProjectiveLineProductChow
open ProjectiveLineProductChowFiberRealization ProjectiveLineProductGraph QuadricReflection

private theorem swap_inv : swapScheme.inv = swapScheme.hom := by
  apply (cancel_epi swapScheme.hom).mp
  rw [Iso.hom_inv_id, swapScheme_comp]

/-- Scheme-theoretic image of the first fiber at any point closure. -/
theorem map_firstFiber (x : projectiveLine ℂ) :
    (firstFiberIdeal ℂ x).map swapScheme.hom = secondFiberIdeal ℂ x := by
  have e := ideal_comap_iso_eq_map_inv swapScheme (firstFiberIdeal ℂ x)
  rw [swap_inv] at e
  rw [← e, firstFiberIdeal, ← Scheme.IdealSheafData.comap_comp, swapScheme_fst]
  rfl

theorem map_secondFiber (x : projectiveLine ℂ) :
    (secondFiberIdeal ℂ x).map swapScheme.hom = firstFiberIdeal ℂ x := by
  rw [← map_firstFiber, ← Scheme.IdealSheafData.map_comp, swapScheme_comp,
    Scheme.IdealSheafData.map_id]

theorem image_first :
    closedImageSubscheme swapScheme.hom (projectiveLineProductZeroFirstCarrier ℂ) =
      projectiveLineProductZeroSecondCarrier ℂ := by
  apply Subtype.ext
  change (projectiveLineProductZeroFirstCarrier ℂ).val.map swapScheme.hom = _
  rw [projectiveLineProductZeroFirstCarrier_val_eq_fiberIdeal,
    projectiveLineProductZeroSecondCarrier_val_eq_fiberIdeal, map_firstFiber]

theorem image_second :
    closedImageSubscheme swapScheme.hom (projectiveLineProductZeroSecondCarrier ℂ) =
      projectiveLineProductZeroFirstCarrier ℂ := by
  apply Subtype.ext
  change (projectiveLineProductZeroSecondCarrier ℂ).val.map swapScheme.hom = _
  rw [projectiveLineProductZeroSecondCarrier_val_eq_fiberIdeal,
    projectiveLineProductZeroFirstCarrier_val_eq_fiberIdeal, map_secondFiber]

/-- The symmetry preserves the original field-induced grading. -/
theorem degree (W : IntegralClosedSubscheme (projectiveLineProduct ℂ)) :
    supportDegree (dimensionFunction ℂ) (closedImageSubscheme swapScheme.hom W) =
      supportDegree (dimensionFunction ℂ) W := by
  have h := supportDegree_imageSubscheme_ofLocallyOfFiniteType ℂ
    (projectiveLineProductStructureMorphism ℂ) swapScheme.hom W
  simpa only [dimensionFunction, imageSubscheme_eq_closedImageSubscheme, swapScheme_over] using h

theorem push_firstCycle :
    gradedClosedImmersionPushforward (dimensionFunction ℂ) (dimensionFunction ℂ)
      swapScheme.hom degree 1 (firstZeroCycle ℂ) = secondZeroCycle ℂ := by
  apply Subtype.ext
  change closedImmersionPushforward ℤ swapScheme.hom
    (fundamentalCycle ℤ (projectiveLineProductZeroFirstCarrier ℂ)) =
      fundamentalCycle ℤ (projectiveLineProductZeroSecondCarrier ℂ)
  rw [closedImmersionPushforward_fundamentalCycle, image_first]

theorem push_secondCycle :
    gradedClosedImmersionPushforward (dimensionFunction ℂ) (dimensionFunction ℂ)
      swapScheme.hom degree 1 (secondZeroCycle ℂ) = firstZeroCycle ℂ := by
  apply Subtype.ext
  change closedImmersionPushforward ℤ swapScheme.hom
    (fundamentalCycle ℤ (projectiveLineProductZeroSecondCarrier ℂ)) =
      fundamentalCycle ℤ (projectiveLineProductZeroFirstCarrier ℂ)
  rw [closedImmersionPushforward_fundamentalCycle, image_second]

/-- Raw rational cycles of dimension one on the quadric. -/
abbrev RulingCycles := cyclesOfDegree ℚ (dimensionFunction ℂ) 1

/-- The original pushforward on raw cycles, before passage to either quotient. -/
def cyclePush : Module.End ℚ RulingCycles :=
  gradedClosedImmersionPushforwardWithCoefficients ℚ (dimensionFunction ℂ)
    (dimensionFunction ℂ) swapScheme.hom degree 1

/-- Choose rational linear combinations of the actual two zero-fiber cycles. -/
def cycleSection : ℚ × ℚ →ₗ[ℚ] RulingCycles where
  toFun ab := ab.1 • cyclesOfDegreeRationalize (dimensionFunction ℂ) 1 (firstZeroCycle ℂ) +
    ab.2 • cyclesOfDegreeRationalize (dimensionFunction ℂ) 1 (secondZeroCycle ℂ)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, add_smul]
    abel
  map_smul' c ab := by
    rcases ab with ⟨a,b⟩
    simp [smul_add, smul_smul]

theorem class_cycleSection (ab : ℚ × ℚ) :
    rationalClassMap (dimensionFunction ℂ) 1 (cycleSection ab) = fiberChowSection ab := by
  simp only [cycleSection, fiberChowSection, LinearMap.coe_mk, AddHom.coe_mk,
    map_add, map_smul, firstZeroRationalChowClass, secondZeroRationalChowClass,
    firstZeroChowClass, secondZeroChowClass, chowRationalize_classMap]

theorem cycleSection_injective : Function.Injective cycleSection := by
  intro x y h
  apply fiberChowSection_injective
  rw [← class_cycleSection, ← class_cycleSection, h]

/-- Transport of representatives is already exact in the raw cycle module. -/
theorem push_cycleSection (a b : ℚ) :
    cyclePush (cycleSection (a,b)) = cycleSection (b,a) := by
  simp only [cyclePush, cycleSection, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
    gradedClosedImmersionPushforward_rationalize, push_firstCycle, push_secondCycle]
  exact add_comm _ _

open ProjectiveLineProductBetti ProjectiveLineProductSpanning ProjectiveLineProductFiberPairedWitness

/-- The existing paired witness is precisely this choice of representative. -/
theorem cycleSection_coordinates (z : ProductH2) :
    cycleSection (coordinateEquiv z) = fiberCycle z := rfl

/-- Factor exchange transports the actual cycle attached to each Betti class.
This follows directly from the two coordinates, before using the Chow quotient. -/
theorem push_fiberCycle (z : ProductH2) : cyclePush (fiberCycle z) = fiberCycle (swap z) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := coordinateSection_surjective z
  have h : swap (coordinateSection (a,b)) = coordinateSection (b,a) := by
    change swap (a • firstClass + b • secondClass) = b • firstClass + a • secondClass
    rw [map_add, map_smul, map_smul, swap_first, swap_second, add_comm]
  have he (p : ℚ × ℚ) : coordinateEquiv (coordinateSection p) = p := coordinateProbe_section p
  rw [h, ← cycleSection_coordinates, ← cycleSection_coordinates, he, he, push_cycleSection]

/-- The existing closed-immersion pushforward along the factor exchange. -/
def push : Module.End ℚ Chow :=
  rationalChowClosedImmersionPushforward (dimensionFunction ℂ) (dimensionFunction ℂ)
    swapScheme.hom degree 1

/-- The representative formula descends through the rational relation span. -/
theorem class_cyclePush (z : RulingCycles) :
    rationalClassMap (dimensionFunction ℂ) 1 (cyclePush z) =
      push (rationalClassMap (dimensionFunction ℂ) 1 z) := rfl

theorem push_section (a b : ℚ) : push (fiberChowSection (a,b)) = fiberChowSection (b,a) := by
  rw [← class_cycleSection, ← class_cyclePush, push_cycleSection, class_cycleSection]

theorem push_first :
    push (firstZeroRationalChowClass ℂ) = secondZeroRationalChowClass ℂ := by
  rw [← fiberChowSection_first, push_section, fiberChowSection_second]

theorem push_second :
    push (secondZeroRationalChowClass ℂ) = firstZeroRationalChowClass ℂ := by
  rw [← fiberChowSection_second, push_section, fiberChowSection_first]

/-- Identification on the entire Chow quotient by generation, independently
of Betti realization or injectivity of the cycle class. -/
theorem push_eq_swapChow : push = swapChow := by
  apply LinearMap.ext
  intro c
  obtain ⟨⟨a,b⟩,rfl⟩ := fiberChowSection_surjective c
  rw [push_section, swapChow_section]

/-- Geometric pushforward on Chow agrees with Betti pullback for this involution. -/
theorem realize_push (c : Chow) :
    ordinaryChowCycleClass (push c) = swap (ordinaryChowCycleClass c) := by
  rw [push_eq_swapChow, chow_square]

end HodgeConjecture.QuadricRulingPush
