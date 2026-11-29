module

public import HodgeConjecture.Realization.Betti.ProjectiveLineSquareFiberPullback
public import HodgeConjecture.Realization.Betti.ProjectiveLineInfinityRamification

@[expose] public section

/-!
# The actual supported square pullback on every projective-line point fiber

Local weights are attached to actual source points. The two branch weights
come from the original local square diagrams, including the reciprocal chart
at infinity. On every regular fiber, actual supported deck symmetry forces
equal coefficients before the independently proved total degree is used.
The supported target retains the separate point contributions.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.ProjectiveLineSquareFiberGysin

open CategoryTheory ProjectiveLineComplexPoints ProjectiveLineSquareFiber
open scoped BigOperators

abbrev Fiber := ProjectiveLineSquareFiberPullback.Fiber
abbrev pulledThom := ProjectiveLineSquareFiberPullback.pulledThom
abbrev unitThom := ProjectiveLineAffinePointTransport.unitThom

/-- Source-local ramification weights, independent of any Chow realization. -/
def localWeight (x : Point) : ℕ := by
  classical
  exact if x = finite 0 ∨ x = infinity then 2 else 1

@[simp] theorem localWeight_zero : localWeight (finite 0) = 2 := by simp [localWeight]
@[simp] theorem localWeight_infinity : localWeight infinity = 2 := by simp [localWeight]

theorem localWeight_finite {b : ℂ} (hb : b ≠ 0) : localWeight (finite b) = 1 := by
  simp [localWeight, finite_injective.eq_iff, finite_ne_infinity, hb]

/-- The actual native H⁰ class with one coefficient at each actual fiber point. -/
def weightedFiberClass (p : Point) : SingularFiniteSupport.H0 (fiber p) :=
  (SingularFiniteSupport.coordinates (fiber p)).symm (fun x ↦ (localWeight x.val : ℚ))

@[simp]
theorem weightedFiberClass_coordinates (p : Point) (x : Fiber p) :
    SingularFiniteSupport.coordinates (fiber p) (weightedFiberClass p) x =
      (localWeight x.val : ℚ) :=
  congrFun ((SingularFiniteSupport.coordinates (fiber p)).apply_symm_apply _) x

theorem weightedFiberClass_regular (a : ℂ) (ha : a ≠ 0) :
    weightedFiberClass (finite a) =
      SingularDegreeZeroNaturality.constantClass (Fiber (finite a)) 1 := by
  classical
  apply (SingularFiniteSupport.coordinates (fiber (finite a))).injective
  funext x
  rw [weightedFiberClass_coordinates, SingularFiniteSupport.coordinates_constantClass]
  rcases ProjectiveLineSquareFiberPullback.fiberPoint_cases a x with rfl | rfl
  · change (localWeight (finite (Complex.sqrt a)) : ℚ) = 1
    simp only [localWeight_finite (sqrt_ne_zero ha), Nat.cast_one]
  · change (localWeight (finite (-Complex.sqrt a)) : ℚ) = 1
    simp only [localWeight_finite (neg_ne_zero.mpr (sqrt_ne_zero ha)), Nat.cast_one]

theorem weightedFiberClass_branch (p : Point) (hf : fiber p = {p}) (hw : localWeight p = 2) :
    weightedFiberClass p =
      (2 : ℚ) • SingularDegreeZeroNaturality.constantClass (Fiber p) 1 := by
  apply (SingularFiniteSupport.coordinates (fiber p)).injective
  funext x
  have hx : x.val = p := by simpa only [hf, Finset.mem_coe, Finset.mem_singleton] using x.property
  rw [weightedFiberClass_coordinates, map_smul, Pi.smul_apply,
    SingularFiniteSupport.coordinates_constantClass, hx, hw]
  norm_num

theorem weightedFiberClass_mass (p : Point) :
    SingularFiniteSupport.sumCoordinates (fiber p) (weightedFiberClass p) = 2 := by
  rcases finite_or_infinity p with ⟨a, rfl⟩ | rfl
  · by_cases ha : a = 0
    · subst a
      rw [weightedFiberClass_branch _ fiber_zero localWeight_zero, map_smul,
        SingularFiniteSupport.sumCoordinates_constantClass, fiber_card_zero]
      norm_num
    · rw [weightedFiberClass_regular a ha, SingularFiniteSupport.sumCoordinates_constantClass,
        fiber_card_finite ha]
      norm_num
  · rw [weightedFiberClass_branch _ fiber_infinity localWeight_infinity, map_smul,
      SingularFiniteSupport.sumCoordinates_constantClass, fiber_card_infinity]
    norm_num

/-- This injectivity is used only when the actual fiber has one point. -/
theorem singletonFiber_forget_injective (p : Point) (hf : fiber p = {p}) :
    Function.Injective (SingularSupports.forget Point (fiber p : Set Point) 2) := by
  have hs : (fiber p : Set Point) = ({p} : Set Point) := by rw [hf, Finset.coe_singleton]
  let e := SingularSupports.equalityEquiv Point hs 2
  have he : (SingularSupports.forget Point ({p} : Set Point) 2).comp e.toLinearMap =
      SingularSupports.forget Point (fiber p : Set Point) 2 := by
    rw [SingularSupports.equalityEquiv_toLinearMap]
    exact SingularSupports.extension_forget Point hs.le 2
  rw [← he]
  exact (ProjectiveLineAffinePointTransport.forget_bijective p).injective.comp e.injective

/-- Infinity's coefficient is certified by its own original reciprocal-chart local square. -/
theorem infinity_pullback_forget :
    SingularSupports.forget Point (fiber infinity : Set Point) 2 (pulledThom infinity) =
      (2 : ℚ) • ProjectiveLineBettiCohomology.coverGenerator := by
  have h := LinearMap.congr_fun
    (ProjectiveLineSquareFiberPullback.fiberPull_forget infinity 2) (unitThom infinity)
  change SingularSupports.forget Point (fiber infinity : Set Point) 2 (pulledThom infinity) =
    SingularCochains.cohomologyPullback pointMap 2
      (SingularSupports.forget Point ({infinity} : Set Point) 2 (unitThom infinity)) at h
  rw [ProjectiveLineAffinePointTransport.unitThom_forget] at h
  have hlocal := ProjectiveLineInfinityRamification.gysin_pullback 1
    ProjectiveLineInfinitySupport.pointUnit
  simp only [ProjectiveLineInfinityGysin.gysin_pointUnit] at hlocal
  exact h.trans hlocal

theorem branch_pullback_unit (p : Point) (hf : fiber p = {p})
    (hlocal : SingularSupports.forget Point (fiber p : Set Point) 2 (pulledThom p) =
      (2 : ℚ) • ProjectiveLineBettiCohomology.coverGenerator) :
    pulledThom p = ProjectiveLineFiniteSupportGysin.supportedGysin (fiber p)
      (weightedFiberClass p) := by
  apply singletonFiber_forget_injective p hf
  change _ = ProjectiveLineFiniteSupportGysin.gysin (fiber p) (weightedFiberClass p)
  rw [hlocal, ProjectiveLineFiniteSupportGysin.gysin_apply, weightedFiberClass_mass]

/-- Every point fiber is computed in original supported H², before support is forgotten. -/
theorem supported_pullback_unit (p : Point) :
    pulledThom p = ProjectiveLineFiniteSupportGysin.supportedGysin (fiber p)
      (weightedFiberClass p) := by
  rcases finite_or_infinity p with ⟨a, rfl⟩ | rfl
  · by_cases ha : a = 0
    · subst a
      exact branch_pullback_unit _ fiber_zero
        (ProjectiveLineSquareFiberPullback.pulledThom_forget _)
    · rw [weightedFiberClass_regular a ha]
      exact ProjectiveLineSquareFiberPullback.unramified_pullback_unit a ha
  · exact branch_pullback_unit _ fiber_infinity infinity_pullback_forget

/-- The formula holds for all actual target singleton H⁰ classes by linearity. -/
theorem supported_pullback (p : Point) (z : ProjectiveLineSupportedPoint.PointH0 p) :
    ProjectiveLineSquareFiberPullback.fiberPull p 2
      (ProjectiveLineSupportedPoint.supportedGysin p z) =
    ProjectiveLineFiniteSupportGysin.supportedGysin (fiber p)
      (SingularFiniteSupport.pointCoordinates p z • weightedFiberClass p) := by
  conv_lhs => rw [SingularFiniteSupport.point_eq_smul_unit p z]
  rw [map_smul, map_smul, map_smul]
  exact congrArg (fun w ↦ SingularFiniteSupport.pointCoordinates p z • w)
    (supported_pullback_unit p)

theorem supported_pullback_coordinates (p : Point) (x : Fiber p) :
    ProjectiveLineSquareFiberPullback.localWeights p (pulledThom p) x =
      (localWeight x.val : ℚ) := by
  rw [supported_pullback_unit]
  change SingularFiniteSupport.coordinates (fiber p)
    ((ProjectiveLineFiniteSupportGysin.gysinEquiv (fiber p)).symm
      (ProjectiveLineFiniteSupportGysin.supportedGysin (fiber p) (weightedFiberClass p))) x = _
  rw [← ProjectiveLineFiniteSupportGysin.gysinEquiv_apply, LinearEquiv.symm_apply_apply]
  exact weightedFiberClass_coordinates p x

end HodgeConjecture.ProjectiveLineSquareFiberGysin

end
