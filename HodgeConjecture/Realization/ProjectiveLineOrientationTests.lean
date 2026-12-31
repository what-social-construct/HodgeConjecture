module

public import HodgeConjecture.Realization.OrientedCycleClass
public import HodgeConjecture.Realization.GeometricHodgeBridge
public import HodgeConjecture.Realization.DeRham.ProjectiveLineResidues
public import HodgeConjecture.Geometry.ProjectiveLineSmooth
public import HodgeConjecture.Realization.Betti.ProjectiveLineConjugation

/-!
# A supported construction and independent tests on the projective line

The trace is normalized on the local Thom class at every closed point.
The degree formula for principal divisors gives descent. Conjugation acts
by -1 on the ambient group and detects all invariant linear functionals.
Restriction to a punctured line has a lift on the chosen point.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ProjectiveLineOrientationTests

open AlgebraicGeometry CategoryTheory SchemeCycles ProjectiveLineCycles
open AmbientCycleClass OpenCycleClass SingularSupports ProjectiveLineProductBetti
open ProjectiveLineBettiCohomology ProjectiveLineConjugation

abbrev δ := dimensionFunction ℂ

def coordinate : LineH2 ≃ₗ[ℚ] ℚ := canonicalBettiEquiv.symm.trans h2Equiv

theorem coordinate_generator : coordinate lineGenerator = 1 := by
  change h2Equiv (canonicalBettiEquiv.symm (canonicalBettiEquiv coverGenerator)) = 1
  rw [LinearEquiv.symm_apply_apply, h2Equiv_coverGenerator]

variable (W : IntegralClosedSubscheme (projectiveLine ℂ)) (hW : supportDegree δ W = 0)

theorem thom_generator :
    forget _ (complexSupport lineStructure W) 2 (pointThom W hW) = lineGenerator :=
  absolute_pointThom W hW

/-- Uniqueness of the transported Thom lift gives injectivity on relative classes.
Its normalization fixes the inverse, including the sign. -/
def traces : Traces lineStructure δ 0 2 := by
  intro Z hZ
  let F := forget _ (complexSupport lineStructure Z) 2
  let t := pointThom Z hZ
  have ht : F t = lineGenerator := thom_generator Z hZ
  have hi : Function.Injective F := by
    intro u v huv
    have h : u - v + t = t := by
      apply pointThom_unique Z hZ
      change F (u - v + t) = _
      rw [map_add, map_sub, huv, sub_self, zero_add]
      exact forget_pointThom Z hZ
    exact sub_eq_zero.mp (add_right_cancel (h.trans (zero_add t).symm))
  refine LinearEquiv.ofBijective (coordinate.toLinearMap.comp F) ⟨coordinate.injective.comp hi, ?_⟩
  intro a
  refine ⟨a • t, ?_⟩
  change coordinate (F (a • t)) = a
  rw [map_smul, ht, map_smul, coordinate_generator, smul_eq_mul, mul_one]

theorem units_eq_thom : units lineStructure δ 0 2 traces W hW = pointThom W hW := by
  apply (traces W hW).injective
  rw [units, LinearEquiv.apply_symm_apply]
  exact (congrArg coordinate (thom_generator W hW) |>.trans coordinate_generator).symm

theorem lower : LowerVanishing lineStructure δ 0 2 :=
  lowerVanishing_of_bound lineStructure δ 0
    (DimensionFunction.ofLocallyOfFiniteType_nonneg ℂ _ lineStructure) 2

/-- The principal degree calculation supplies the actual component residues. -/
theorem residues : HasComponentResidues lineStructure δ 0 1 (units lineStructure δ 0 2 traces) := by
  apply (hasComponentResidues_iff _ _ _ _ _ lower).mpr
  have ht : units lineStructure δ 0 2 traces = pointThom := funext fun Z ↦
    funext fun hZ ↦ units_eq_thom Z hZ
  rw [ht]
  exact pointThom_hasResidues

def cl := ofTraces lineStructure δ 0 1 traces lower residues

theorem cl_eq : cl = canonicalCycleClass := by
  apply OpenCycleClass.ext δ 0
  intro Z hZ
  rw [cl, ofTraces_fundamentalClass, absolute, units_eq_thom, forget_pointThom]

/-- The actual conjugation pullback, transported along the canonical homeomorphism. -/
def conjugation : Module.End ℚ LineH2 :=
  canonicalBettiEquiv.toLinearMap.comp
    ((SingularCochains.cohomologyPullback pointMap 2).hom.comp
      canonicalBettiEquiv.symm.toLinearMap)

theorem conjugation_apply (x : LineH2) : conjugation x = -x := by
  change canonicalBettiEquiv (SingularCochains.cohomologyPullback pointMap 2
    (canonicalBettiEquiv.symm x)) = _
  rw [cohomologyPullback_conj, map_neg, LinearEquiv.apply_symm_apply]

theorem detect (φ : Module.Dual ℚ LineH2) (h : φ.comp conjugation = φ) (x : LineH2) :
    φ x = 0 := by
  have hx := LinearMap.congr_fun h x
  rw [LinearMap.comp_apply, conjugation_apply, map_neg] at hx
  exact neg_eq_self.mp hx

include hW in
theorem away_zero (x : LineH2) : away lineStructure 2 W x = 0 := by
  change x ∈ LinearMap.ker (away lineStructure 2 W)
  rw [ker_away lineStructure δ 0 2 traces W hW, absolute, units_eq_thom, thom_generator]
  apply Submodule.mem_span_singleton.mpr
  refine ⟨coordinate x, coordinate.injective ?_⟩
  rw [map_smul, coordinate_generator, smul_eq_mul, mul_one]

include hW in
theorem target_at_point : GeometricHodge.At lineStructure 1 1 cl := by
  refine GeometricHodge.at_of_invariant_tests
    (f := lineStructure) (d := 1) (p := 1) (B := ⊥)
    cl (fun _ : Unit ↦ away lineStructure 2 W) (fun _ ↦ conjugation) bot_le ?_ ?_ ?_
  · intro _ x
    exact (away_zero W hW _).trans (away_zero W hW x).symm
  · intro φ hf _ x _
    exact detect φ (hf ()) x
  · intro _ x hx
    obtain ⟨a, ha⟩ := lift_away lineStructure δ 0 1 traces lower residues W hW x hx
    exact ⟨_, ha⟩

theorem target : GeometricHodge.At lineStructure 1 1 cl :=
  target_at_point (pointSupport _ (projectiveLineInfinity ℂ))
    (supportDegree_pointSupport_eq_zero_of_ne_genericPoint ℂ _
      ProjectiveLineBettiCycleClass.infinity_ne_genericPoint)

end HodgeConjecture.ProjectiveLineOrientationTests
