-- Import proof bodies for the dependency checks at the end.
import HodgeConjecture.MathlibCompat.DeclarationDependencies
import HodgeConjecture.Realization.GeometricHodgeCriteria
import HodgeConjecture.Realization.ProjectiveLineOrientationTests
import HodgeConjecture.Realization.Betti.GeometricTests
import Lean.Util.CollectAxioms

/-! Verification of the geometric maps, comparison and independent tests. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let names := [
    `HodgeConjecture.GeometricHodge.degree_etale,
    `HodgeConjecture.GeometricHodge.smooth_dominator,
    `HodgeConjecture.GeometricHodge.componentCycleZero,
    `HodgeConjecture.GeometricHodge.componentCycleZero_normalized,
    `HodgeConjecture.GeometricHodge.componentCycleZero_respectsSupports,
    `HodgeConjecture.GeometricHodge.componentCycleZero_injective,
    `HodgeConjecture.GeometricHodge.componentCycleZero_bijective,
    `HodgeConjecture.GeometricHodge.reconstructZero_rightInverse,
    `HodgeConjecture.GeometricHodge.at_zero_iff_componentPaths,
    `HodgeConjecture.GeometricHodge.at_zeroDimensional,
    `HodgeConjecture.GeometricHodge.chow_subsingleton_of_dim_lt,
    `HodgeConjecture.GeometricHodge.hodgeClasses_eq_bot_of_dim_lt,
    `HodgeConjecture.GeometricHodge.at_of_dim_lt,
    `HodgeConjecture.SheafCohomology.ScalarRestriction.constantCohomology_map_smul_id,
    `HodgeConjecture.SheafCohomology.ScalarRestriction.cohomologyIso_hom_naturality,
    `HodgeConjecture.SheafCohomology.ScalarRestriction.derivedProjection_comp,
    `HodgeConjecture.GeometricHodge.Variety.comparison_injective,
    `HodgeConjecture.GeometricHodge.Variety.comparison_bijective,
    `HodgeConjecture.GeometricHodge.comparison_zero_of_componentPaths,
    `HodgeConjecture.GeometricHodge.comparison_filtration,
    `HodgeConjecture.GeometricHodge.pureZero,
    `HodgeConjecture.GeometricHodge.opposed_of_tests,
    `HodgeConjecture.GeometricHodge.mem_piece_iff,
    `HodgeConjecture.AmbientCycleClass.traceOfRemoval,
    `HodgeConjecture.AmbientCycleClass.ker_away,
    `HodgeConjecture.AmbientCycleClass.lift_away,
    `HodgeConjecture.GeometricHodge.orientedCycle_support,
    `HodgeConjecture.PeriodDetection.ker_eq_span,
    `HodgeConjecture.GeometricHodge.ker_period,
    `HodgeConjecture.GeometricHodge.detect_by_periods,
    `HodgeConjecture.GeometricHodge.at_of_periods,
    `HodgeConjecture.GeometricHodge.fromLocalData,
    `HodgeConjecture.GeometricHodge.statement_of_traces_and_periods,
    `HodgeConjecture.ProjectiveLineOrientationTests.traces,
    `HodgeConjecture.ProjectiveLineOrientationTests.residues,
    `HodgeConjecture.ProjectiveLineOrientationTests.cl_eq,
    `HodgeConjecture.ProjectiveLineOrientationTests.detect,
    `HodgeConjecture.ProjectiveLineOrientationTests.target,
    `HodgeConjecture.PinchDescent.push_kernel,
    `HodgeConjecture.PinchDescent.kernel_lift_of_generators,
    `HodgeConjecture.QuadricGeometricTests.cone_kernel,
    `HodgeConjecture.QuadricGeometricTests.detect,
    `HodgeConjecture.QuadricGeometricTests.signed_section,
    `HodgeConjecture.QuadricGeometricTests.kernel_outside_known,
    `HodgeConjecture.QuadricGeometricTests.target]
  for name in names do
    unless (env.find? name).isSome do throwError "Missing {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"
  logInfo m!"Verified {names.length} declarations with the permitted axioms"

  let verify : Name → List Name → List Name → CommandElabM Unit := fun (goal : Name) (required excluded : List Name) ↦ do
    let deps := HodgeConjecture.Research.declarationDependencies env goal
    for d in required do
      unless deps.contains d do throwError "Missing dependency {d} for {goal}"
    for d in excluded do
      unless (env.find? d).isSome do throwError "Unknown declaration {d}"
      if deps.contains d then throwError "Unexpected dependency {d} for {goal}"
    logInfo m!"Verified proof dependencies for {goal}"
  verify `HodgeConjecture.QuadricGeometricTests.target
    [`HodgeConjecture.PinchDescent.push_kernel,
      `HodgeConjecture.PinchDescent.kernel_lift_of_generators,
      `HodgeConjecture.QuadricGeometricTests.detect,
      `HodgeConjecture.QuadricGeometricTests.graph_witness,
      `HodgeConjecture.QuadricGeometricTests.line_generator,
      `HodgeConjecture.QuadricGraphNeighborhood.graphHomotopy,
      `HodgeConjecture.GeometricHodge.at_of_invariant_tests]
    [`HodgeConjecture.QuadricHodgeTarget.target,
      `HodgeConjecture.QuadricCoverage.algebraic,
      `HodgeConjecture.ProjectiveLineProductChowFiberRealization.ordinaryChowCycleClass_surjective,
      `HodgeConjecture.QuadricSpecialization.sp_kernel,
      `HodgeConjecture.QuadricSpecialization.specialize_kernel]
  verify `HodgeConjecture.ProjectiveLineOrientationTests.target
    [`HodgeConjecture.ProjectiveLineProductBetti.pointThom_hasResidues,
      `HodgeConjecture.ProjectiveLineConjugation.cohomologyPullback_conj,
      `HodgeConjecture.AmbientCycleClass.lift_away]
    [`HodgeConjecture.ProjectiveLineBettiCycleClass.cycleClass_surjective]
  verify `HodgeConjecture.GeometricHodge.statement_of_traces_and_periods
    [`HodgeConjecture.GeometricHodge.at_of_dim_lt,
      `HodgeConjecture.GeometricHodge.at_zero_of_componentPaths,
      `HodgeConjecture.PeriodDetection.ker_eq_span,
      `HodgeConjecture.AmbientCycleClass.ofComponentResidues]
    [`HodgeConjecture.QuadricGeometricTests.target,
      `HodgeConjecture.ProjectiveLineOrientationTests.target]
  verify `HodgeConjecture.GeometricHodge.Variety.comparison_bijective
    [`HodgeConjecture.SheafCohomology.ScalarRestriction.derivedProjection_comp,
      `HodgeConjecture.SheafCohomology.ScalarRestriction.constantCohomology_map_smul_id]
    [`HodgeConjecture.GeometricHodge.Statement,
      `HodgeConjecture.GeometricHodge.fromLocalData]
