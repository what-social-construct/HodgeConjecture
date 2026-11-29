module

public import HodgeConjecture.Realization.Betti.ProjectiveLineSquareFiberGysin
public import HodgeConjecture.Realization.Betti.ProjectiveLineCycleClass
public import HodgeConjecture.Realization.Chow.ProjectiveLineSquareFiber
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

@[expose] public section

/-!
# Actual native square fibres and original weighted point cycles

Mathlib's original closed-point equivalence identifies every native fibre
point with every actual source scheme point in the actual fibre. Native
supported-pullback coefficients and algebraic local fibre lengths were
computed independently; they agree at the same original scheme images.

The raw point-cycle formula, its actual composite source grading and its
ordinary quotient are retained. This bridge contains no aggregate or
certificate, and does not define native supported pullback from Chow classes.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.ProjectiveLineSquareFiberCycle

open AlgebraicGeometry CategoryTheory SchemeCycles ProjectiveLineCycles
open ProjectiveLineComplexPoints ProjectiveLineSquareChow ProjectiveLineSquareFiber
open scoped BigOperators

abbrev scheme := projectiveLine ℂ
abbrev map := ProjectiveLineSquare.square ℂ
abbrev BaseCycle := cyclesOfDegree ℚ (dimensionFunction ℂ) 0
abbrev CoverCycle := cyclesOfDegree ℚ (sourceDimension ℂ) 0
abbrev Fiber := ProjectiveLineSquareFiberGysin.Fiber

/-- The actual original scheme image, before forming any cycle. -/
def schemePoint (p : Point) : scheme := schemeMorphism p (default : Spec (.of ℂ))

/-- The official algebraically closed field equivalence on the same original sections. -/
def closedPointEquiv : Point ≃ closedPoints scheme :=
  pointEquivClosedPoint (baseStructure ℂ)

theorem schemePoint_eq_closedPoint (p : Point) : schemePoint p = (closedPointEquiv p).val := by
  change schemeMorphism p (default : Spec (.of ℂ)) =
    schemeMorphism p (IsLocalRing.closedPoint ℂ)
  exact congrArg (schemeMorphism p) (Subsingleton.elim _ _)

theorem schemePoint_injective : Function.Injective schemePoint := by
  intro p q h
  apply closedPointEquiv.injective
  apply Subtype.ext
  exact (schemePoint_eq_closedPoint p).symm.trans (h.trans (schemePoint_eq_closedPoint q))

theorem schemePoint_isClosed (p : Point) : IsClosed ({schemePoint p} : Set scheme) := by
  rw [schemePoint_eq_closedPoint]
  exact (closedPointEquiv p).property

theorem schemePoint_finite (a : ℂ) : schemePoint (finite a) = ProjectiveLineAffineChart.center ℂ a := by
  change ProjectiveLineAffineChart.finiteSection ℂ a (default : Spec (.of ℂ)) = _
  exact ProjectiveLineAffineChart.finiteSection_base ℂ a default

theorem schemePoint_infinity : schemePoint infinity = projectiveLineInfinity ℂ :=
  infinity_base default

theorem schemePoint_ne_genericPoint (p : Point) : schemePoint p ≠ genericPoint scheme := by
  rcases finite_or_infinity p with ⟨a, rfl⟩ | rfl
  · rw [schemePoint_finite]
    exact ProjectiveLineAffineChart.center_ne_genericPoint ℂ a
  · rw [schemePoint_infinity]
    exact Infinity.ne_genericPoint ℂ

/-- The same actual section composition induces the original scheme-point square. -/
theorem schemePoint_square (p : Point) : schemePoint (pointMap p) = map (schemePoint p) := rfl

def pointOfSchemeClosedPoint (x : scheme) (hx : IsClosed ({x} : Set scheme)) : Point :=
  closedPointEquiv.symm ⟨x, hx⟩

theorem schemePoint_pointOfSchemeClosedPoint (x : scheme) (hx : IsClosed ({x} : Set scheme)) :
    schemePoint (pointOfSchemeClosedPoint x hx) = x := by
  rw [schemePoint_eq_closedPoint]
  exact congrArg Subtype.val (closedPointEquiv.apply_symm_apply ⟨x, hx⟩)

def nativePreimage (p : Point)
    (x : ProjectiveLineSquareFiberChow.Fiber (schemePoint p)) : Point :=
  pointOfSchemeClosedPoint x.val
    (ProjectiveLineSquareFiberChow.source_isClosed (schemePoint p)
      (schemePoint_ne_genericPoint p) x.val
      ((ProjectiveLineSquareFiberChow.mem_schemeFiber_iff x.val (schemePoint p)).mp x.property))

theorem nativePreimage_image (p : Point)
    (x : ProjectiveLineSquareFiberChow.Fiber (schemePoint p)) :
    schemePoint (nativePreimage p x) = x.val :=
  schemePoint_pointOfSchemeClosedPoint _ _

theorem nativePreimage_mem (p : Point)
    (x : ProjectiveLineSquareFiberChow.Fiber (schemePoint p)) : nativePreimage p x ∈ fiber p := by
  apply (mem_fiber_iff _ _).mpr
  apply schemePoint_injective
  rw [schemePoint_square, nativePreimage_image]
  exact (ProjectiveLineSquareFiberChow.mem_schemeFiber_iff x.val (schemePoint p)).mp x.property

/-- Every native fibre point is matched to every actual scheme fibre point, without dropping supports. -/
def nativeFiberEquiv (p : Point) :
    Fiber p ≃ ProjectiveLineSquareFiberChow.Fiber (schemePoint p) where
  toFun x := ⟨schemePoint x.val, (ProjectiveLineSquareFiberChow.mem_schemeFiber_iff _ _).mpr (by
    rw [← schemePoint_square, (mem_fiber_iff x.val p).mp x.property])⟩
  invFun x := ⟨nativePreimage p x, nativePreimage_mem p x⟩
  left_inv x := by
    apply Subtype.ext
    apply schemePoint_injective
    exact nativePreimage_image p _
  right_inv x := Subtype.ext (nativePreimage_image p x)

@[simp]
theorem nativeFiberEquiv_apply (p : Point) (x : Fiber p) :
    (nativeFiberEquiv p x).val = schemePoint x.val := rfl

/-- Native local weights agree with independently computed actual scheme-fibre lengths. -/
theorem localWeight_eq_multiplicity (x : Point) :
    ProjectiveLineSquareFiberGysin.localWeight x = finiteFiberMultiplicity map (schemePoint x) := by
  rcases finite_or_infinity x with ⟨a, rfl⟩ | rfl
  · by_cases ha : a = 0
    · subst a
      rw [ProjectiveLineSquareFiberGysin.localWeight_zero, schemePoint_finite,
        ProjectiveLineAffineChart.center_zero, ProjectiveLineSquareFiberChow.finiteFiberMultiplicity_zero]
    · rw [ProjectiveLineSquareFiberGysin.localWeight_finite ha, schemePoint_finite,
        ProjectiveLineSquareFiberChow.finiteFiberMultiplicity_center a ha]
  · rw [ProjectiveLineSquareFiberGysin.localWeight_infinity, schemePoint_infinity,
      ProjectiveLineSquareFiberChow.finiteFiberMultiplicity_infinity]

/-- The coefficient of the actual supported pullback is the actual local scheme length. -/
theorem nativeLocalCoefficient_eq_multiplicity (p : Point) (x : Fiber p) :
    ProjectiveLineSquareFiberPullback.localWeights p (ProjectiveLineSquareFiberGysin.pulledThom p) x =
      (finiteFiberMultiplicity map (schemePoint x.val) : ℚ) := by
  rw [ProjectiveLineSquareFiberGysin.supported_pullback_coordinates, localWeight_eq_multiplicity]

def pointRepresentative (p : Point) : BaseCycle :=
  pointCycle ℂ ℚ (schemePoint p) (schemePoint_ne_genericPoint p)

def pointClass (p : Point) : BaseChow ℂ :=
  rationalClassMap (dimensionFunction ℂ) 0 (pointRepresentative p)

/-- The raw fibre representative uses every actual native source point and its independently computed weight. -/
def fiberRepresentative (p : Point) : BaseCycle :=
  ∑ x : Fiber p, (ProjectiveLineSquareFiberGysin.localWeight x.val : ℚ) • pointRepresentative x.val

def sourceFiberRepresentative (p : Point) : CoverCycle := coverCycle ℂ (fiberRepresentative p)

/-- The same original point representative at an actual scheme-fiber index. -/
def schemeFiberPointRepresentative (p : Point)
    (x : ProjectiveLineSquareFiberChow.Fiber (schemePoint p)) : BaseCycle :=
  pointCycle ℂ ℚ x.val
    (ProjectiveLineSquareFiberChow.source_ne_genericPoint (schemePoint p)
      (schemePoint_ne_genericPoint p) x.val
      ((ProjectiveLineSquareFiberChow.mem_schemeFiber_iff x.val (schemePoint p)).mp x.property))

theorem schemeFiberPointRepresentative_native (p : Point) (x : Fiber p) :
    schemeFiberPointRepresentative p (nativeFiberEquiv p x) = pointRepresentative x.val := by
  apply Subtype.ext
  rfl

/-- An original scheme-fiber summand, keeping its actual local length. -/
def schemeFiberSummand (p : Point)
    (x : ProjectiveLineSquareFiberChow.Fiber (schemePoint p)) : BaseCycle :=
  (finiteFiberMultiplicity map x.val : ℚ) • schemeFiberPointRepresentative p x

theorem schemeFiberSummand_native (p : Point) (x : Fiber p) :
    schemeFiberSummand p (nativeFiberEquiv p x) =
      (ProjectiveLineSquareFiberGysin.localWeight x.val : ℚ) • pointRepresentative x.val := by
  change (finiteFiberMultiplicity map (schemePoint x.val) : ℚ) •
    schemeFiberPointRepresentative p (nativeFiberEquiv p x) = _
  rw [schemeFiberPointRepresentative_native, localWeight_eq_multiplicity]

theorem schemeFiberSum_reindex (p : Point) :
    (∑ x : Fiber p, schemeFiberSummand p (nativeFiberEquiv p x)) =
      ∑ x : ProjectiveLineSquareFiberChow.Fiber (schemePoint p), schemeFiberSummand p x :=
  (nativeFiberEquiv p).sum_comp (schemeFiberSummand p)

theorem fiberRepresentative_eq_schemeFiberCycle (p : Point) :
    fiberRepresentative p = ProjectiveLineSquareFiberChow.fiberCycle (schemePoint p)
      (schemePoint_ne_genericPoint p) := by
  calc
    _ = ∑ x : Fiber p, schemeFiberSummand p (nativeFiberEquiv p x) := by
      unfold fiberRepresentative
      apply Finset.sum_congr rfl
      intro x _
      exact (schemeFiberSummand_native p x).symm
    _ = ∑ x : ProjectiveLineSquareFiberChow.Fiber (schemePoint p), schemeFiberSummand p x :=
      schemeFiberSum_reindex p
    _ = _ := rfl

theorem sourceFiberRepresentative_eq_schemeFiberCycle (p : Point) :
    sourceFiberRepresentative p = ProjectiveLineSquareFiberChow.sourceFiberCycle (schemePoint p)
      (schemePoint_ne_genericPoint p) :=
  congrArg (coverCycle ℂ) (fiberRepresentative_eq_schemeFiberCycle p)

theorem fiberRepresentative_val_eq_schemeFiberCycle (p : Point) :
    (fiberRepresentative p).val = (ProjectiveLineSquareFiberChow.fiberCycle (schemePoint p)
      (schemePoint_ne_genericPoint p)).val :=
  congrArg (fun z : BaseCycle ↦ z.val) (fiberRepresentative_eq_schemeFiberCycle p)

/-- Original raw finite-fibre pullback is the same actual native-weighted representative. -/
theorem finiteFiberPullback_pointRepresentative (p : Point) :
    finiteFiberPullback map ℚ (pointRepresentative p).val = (fiberRepresentative p).val :=
  (ProjectiveLineSquareFiberChow.finiteFiberPullback_pointCycle_val
    (schemePoint p) (schemePoint_ne_genericPoint p)).trans
      (fiberRepresentative_val_eq_schemeFiberCycle p).symm

/-- The original graded map has exactly the composite-structure grading on this same representative. -/
theorem gradedFiniteFiberPullback_pointRepresentative (p : Point) :
    gradedFiniteFiberPullback map ℂ ℚ (baseStructure ℂ) 0 (pointRepresentative p) =
      sourceFiberRepresentative p := by
  rw [sourceFiberRepresentative_eq_schemeFiberCycle]
  exact ProjectiveLineSquareFiberChow.gradedFiniteFiberPullback_point
    (schemePoint p) (schemePoint_ne_genericPoint p)

theorem actualPull_pointClass (p : Point) :
    actualPull ℂ (pointClass p) = rationalClassMap (sourceDimension ℂ) 0 (sourceFiberRepresentative p) := by
  rw [sourceFiberRepresentative_eq_schemeFiberCycle]
  exact ProjectiveLineSquareFiberChow.actualPull_pointClass
    (schemePoint p) (schemePoint_ne_genericPoint p)

def fiberClass (p : Point) : BaseChow ℂ :=
  rationalClassMap (dimensionFunction ℂ) 0 (fiberRepresentative p)

theorem fiberClass_eq (p : Point) : fiberClass p =
    ∑ x : Fiber p, (ProjectiveLineSquareFiberGysin.localWeight x.val : ℚ) • pointClass x.val := by
  simp only [fiberClass, fiberRepresentative, map_sum, map_smul, pointClass]

theorem chowEquiv_pull_pointClass_eq_fiberClass (p : Point) :
    chowEquiv ℂ (actualPull ℂ (pointClass p)) = fiberClass p := by
  have hs : rationalClassMap (sourceDimension ℂ) 0 (sourceFiberRepresentative p) =
      (chowEquiv ℂ).symm (fiberClass p) :=
    (chowEquiv_symm_classMap ℂ (fiberRepresentative p)).symm
  exact (congrArg (chowEquiv ℂ) ((actualPull_pointClass p).trans hs)).trans
    ((chowEquiv ℂ).apply_symm_apply (fiberClass p))

theorem chowEquiv_pull_pointClass (p : Point) :
    chowEquiv ℂ (actualPull ℂ (pointClass p)) =
      ∑ x : Fiber p, (ProjectiveLineSquareFiberGysin.localWeight x.val : ℚ) • pointClass x.val :=
  (chowEquiv_pull_pointClass_eq_fiberClass p).trans (fiberClass_eq p)

theorem pointClass_cycleClass (p : Point) :
    ProjectiveLineBettiCycleClass.cycleClass (pointClass p) =
      ProjectiveLineBettiCohomology.coverGenerator :=
  ProjectiveLineBettiCycleClass.cycleClass_pointCycle _ _

theorem fiberClass_cycleClass (p : Point) :
    ProjectiveLineBettiCycleClass.cycleClass (fiberClass p) =
      (2 : ℚ) • ProjectiveLineBettiCohomology.coverGenerator := by
  have hm := ProjectiveLineSquareFiberGysin.weightedFiberClass_mass p
  rw [SingularFiniteSupport.sumCoordinates_apply] at hm
  simp_rw [ProjectiveLineSquareFiberGysin.weightedFiberClass_coordinates] at hm
  rw [fiberClass_eq, map_sum]
  simp_rw [map_smul, pointClass_cycleClass]
  rw [← Finset.sum_smul, hm]

/-- The ordinary comparison starts with the actual native supported pullback before forgetting support. -/
theorem supported_cycleClass_comparison (p : Point) :
    SingularSupports.forget Point (fiber p : Set Point) 2
      (ProjectiveLineSquareFiberGysin.pulledThom p) =
        ProjectiveLineBettiCycleClass.cycleClass (fiberClass p) := by
  rw [ProjectiveLineSquareFiberGysin.supported_pullback_unit]
  change ProjectiveLineFiniteSupportGysin.gysin (fiber p)
    (ProjectiveLineSquareFiberGysin.weightedFiberClass p) = _
  rw [ProjectiveLineFiniteSupportGysin.gysin_apply,
    ProjectiveLineSquareFiberGysin.weightedFiberClass_mass, fiberClass_cycleClass]

/-- The same supported comparison binds the original flat Chow pullback itself. -/
theorem actualPull_supported_cycleClass_comparison (p : Point) :
    SingularSupports.forget Point (fiber p : Set Point) 2
      (ProjectiveLineSquareFiberGysin.pulledThom p) =
        ProjectiveLineBettiCycleClass.cycleClass (chowEquiv ℂ (actualPull ℂ (pointClass p))) := by
  rw [chowEquiv_pull_pointClass_eq_fiberClass]
  exact supported_cycleClass_comparison p

end HodgeConjecture.ProjectiveLineSquareFiberCycle

end
