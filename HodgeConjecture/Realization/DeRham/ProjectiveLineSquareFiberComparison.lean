module

public import HodgeConjecture.Realization.DeRham.ProjectiveLineSquareFiberCycle
public import HodgeConjecture.Realization.Chow.FiniteCoverCoverage
public import HodgeConjecture.Realization.DeRham.ProjectiveLineCoverageCertificate

@[expose] public section

/-!
# Actual weighted square fibers supply the unchanged full projective-line target

The upstairs representative is the actual source fiber, with its native
supported coefficients matched to the original scheme-theoretic lengths.
Its supported comparison supplies the column for the same full Hodge model.
Original finite-flat pullback, original pushforward and global rank two give
the normalized representative of the same target point class.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.ProjectiveLineSquareFiberComparison

open AlgebraicGeometry CategoryTheory SchemeCycles ProjectiveLineCycles ProjectiveLineComplexPoints
open scoped BigOperators

abbrev scheme := projectiveLine ℂ
abbrev cover := ProjectiveLineSquare.square ℂ
abbrev BaseChow := ProjectiveLineSquareChow.BaseChow ℂ
abbrev CoverChow := ProjectiveLineSquareChow.CoverChow ℂ
abbrev Betti := ProjectiveLineBettiComplexification.Betti
abbrev model := ProjectiveLineCoverageCertificate.model
abbrev basis := ProjectiveLineCoverageCertificate.basis
abbrev sourceComparison := ProjectiveLineSquareChow.chowEquiv ℂ
abbrev actualPull := ProjectiveLineSquareChow.actualPull ℂ
abbrev actualPush := ProjectiveLineSquareChow.actualPush ℂ
abbrev schemePoint := ProjectiveLineSquareFiberCycle.schemePoint
abbrev pointClass := ProjectiveLineSquareFiberCycle.pointClass

theorem pointClass_cycleClass (p : Point) :
    model.cycleClass (pointClass p) = ProjectiveLineBettiCohomology.coverGenerator :=
  ProjectiveLineBettiCycleClass.cycleClass_pointCycle _ _

/-- The original native trace and actual global finite-flat rank are retained. -/
def transfer (p : Point) : RationalDegreeTransfer Betti Betti where
  pull := ProjectiveLineSquareRamification.degreeTransfer.pull
  push := ProjectiveLineSquareRamification.degreeTransfer.push
  degree := cover.finrank (schemePoint p)
  degree_ne_zero := by rw [ProjectiveLineSquare.square_finrank]; decide
  push_comp_pull := by
    rw [ProjectiveLineSquare.square_finrank]
    exact ProjectiveLineSquareRamification.degreeTransfer.push_comp_pull

theorem degree_eq_two (p : Point) : (transfer p).degree = 2 :=
  ProjectiveLineSquare.square_finrank ℂ (schemePoint p)

theorem degree_eq_geometric_rank (p : Point) (x : scheme) :
    (transfer p).degree = cover.finrank x := by
  rw [degree_eq_two, ProjectiveLineSquare.square_finrank]

def upstairsCycleClass : CoverChow →ₗ[ℚ] Betti :=
  model.cycleClass.comp sourceComparison.toLinearMap

/-- The literal weighted original source representative, before the ordinary quotient. -/
def upstairsCycles (p : Point) (_ : Unit) : CoverChow :=
  rationalClassMap (ProjectiveLineSquareChow.sourceDimension ℂ) 0
    (ProjectiveLineSquareFiberCycle.sourceFiberRepresentative p)

theorem upstairsCycles_eq_actualPull (p : Point) (j : Unit) :
    upstairsCycles p j = actualPull (pointClass p) :=
  (ProjectiveLineSquareFiberCycle.actualPull_pointClass p).symm

/-- This compares the actual weighted scheme fiber with the original supported pullback. -/
theorem supported_fiber_comparison (p : Point) :
    upstairsCycleClass (upstairsCycles p ()) =
      SingularSupports.forget Point (ProjectiveLineSquareFiber.fiber p : Set Point) 2
        (ProjectiveLineSquareFiberPullback.pulledThom p) := by
  rw [upstairsCycles_eq_actualPull]
  exact (ProjectiveLineSquareFiberCycle.actualPull_supported_cycleClass_comparison p).symm

theorem push_comparison (p : Point) :
    model.cycleClass.comp actualPush = (transfer p).push.comp upstairsCycleClass := by
  apply LinearMap.ext
  intro z
  dsimp only [LinearMap.comp_apply, transfer, ProjectiveLineSquareRamification.degreeTransfer]
  rw [ProjectiveLineSquareGysin.push_eq_id, LinearMap.id_apply]
  change rationalChowDegree ℂ (actualPush z) • ProjectiveLineBettiCohomology.coverGenerator =
    rationalChowDegree ℂ (sourceComparison z) • ProjectiveLineBettiCohomology.coverGenerator
  rw [ProjectiveLineSquareChow.degree_push]

theorem target_column (j : Unit) :
    (basis.equivFun.symm (fun i ↦ (1 : Matrix Unit Unit ℚ) i j) : Betti) =
      ProjectiveLineBettiCohomology.coverGenerator := by
  rw [Module.Basis.equivFun_symm_apply]
  cases j
  simpa using ProjectiveLineCoverageCertificate.basis_vector ()

theorem upstairs_columns (p : Point) (j : Unit) :
    upstairsCycleClass (upstairsCycles p j) =
      (transfer p).pull (basis.equivFun.symm (fun i ↦ (1 : Matrix Unit Unit ℚ) i j) : Betti) := by
  cases j
  rw [supported_fiber_comparison, target_column]
  have h := LinearMap.congr_fun
    (ProjectiveLineSquareFiberPullback.fiberPull_forget p 2)
    (ProjectiveLineAffinePointTransport.unitThom p)
  change SingularSupports.forget Point (ProjectiveLineSquareFiber.fiber p : Set Point) 2
      (ProjectiveLineSquareFiberPullback.pulledThom p) =
    (transfer p).pull (SingularSupports.forget Point ({p} : Set Point) 2
      (ProjectiveLineAffinePointTransport.unitThom p)) at h
  rw [ProjectiveLineAffinePointTransport.unitThom_forget] at h
  exact h

theorem geometric_chow_push_pull (p : Point) (z : BaseChow) :
    actualPush (actualPull z) = ((transfer p).degree : ℚ) • z := by
  rw [degree_eq_two]
  simpa only [Nat.cast_ofNat, two_smul] using ProjectiveLineSquareChow.push_pull ℂ z

def certificate (p : Point) : FiniteCoverageCertificate.Certificate model basis :=
  FiniteCoverageCertificate.of_degree_transfer model basis upstairsCycleClass (transfer p)
    actualPush (push_comparison p) (upstairsCycles p) 1
    ProjectiveLineCoverageCertificate.arithmetic (upstairs_columns p)

theorem accepted (p : Point) : FiniteCoverageCertificate.check (certificate p) = true := by
  change ModularRankCertificate.check (1 : Matrix Unit Unit ℚ)
    ProjectiveLineCoverageCertificate.arithmetic = true
  decide +kernel

/-- Normalization recovers the same original target point class in ordinary Chow. -/
theorem normalized_cycles (p : Point) (j : Unit) : (certificate p).cycles j = pointClass p := by
  change ((transfer p).degree : ℚ)⁻¹ • actualPush (upstairsCycles p j) = _
  rw [upstairsCycles_eq_actualPull, geometric_chow_push_pull, smul_smul, degree_eq_two]
  norm_num

theorem model_satisfies_from_actual_fiber (p : Point) : RationalHodgeConjectureAt model :=
  FiniteCoverageCertificate.rationalHodgeConjectureAt_of_check (certificate p) (accepted p)

end HodgeConjecture.ProjectiveLineSquareFiberComparison

end
