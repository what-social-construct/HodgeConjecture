module

public import HodgeConjecture.Geometry.DiagonalToricBoundary
public import HodgeConjecture.Realization.Chow.Examples.SplitDiagonalOrbit
public import HodgeConjecture.Realization.Chow.Examples.SplitProbeRecovery
public import Lean.Util.CollectAxioms

/-!
Regression checks for the diagonal weights, the projective model, and
the orbit of the all-pairs Chow correspondence. From the repository root
run `lake build HodgeConjecture.Geometry.DiagonalToricBoundary
HodgeConjecture.Realization.Chow.Examples.SplitDiagonalOrbit
HodgeConjecture.Realization.Chow.Examples.SplitProbeRecovery`
and `lake env lean research/DiagonalToricVerification.lean`.
-/

@[expose] public section

set_option autoImplicit false

section

open HodgeConjecture AlgebraicGeometry
open HodgeConjecture.DiagonalToric HodgeConjecture.SplitDiagonalAction
open HodgeConjecture.SplitResidualProbes

variable {I : Type} [Fintype I] [DecidableEq I]

example (b : I) : IsOpenImmersion (torusInclusion ℚ b) := inferInstance

example (b : I) : IsDominant (torusInclusion ℚ b) := inferInstance

example : IsProper (ProjectiveToric.structureMap (DiagonalWeights.weight (I := I)) ℚ) :=
  ProjectiveToric.proper _ _

example : entry ℚ (0 : Fin 2) 1 * entry ℚ (1 : Fin 2) 0 = entry ℚ (0 : Fin 2) 0 ^ 2 :=
  opposite ℚ 0 0 1

example : orbitSpan ℚ (residualProjection ℚ (Fin 2) (allPairs ℚ (Fin 2))) = residual ℚ (Fin 2) ∧
    Algebra.adjoin ℚ (Set.range (probe ℚ (I := Fin 2))) ≠ ⊤ :=
  ⟨orbitSpan_allPairs ℚ _, fun h ↦ (adjoin_probes_eq_top_iff ℚ (I := Fin 2)).mp h (by decide)⟩

example : orbitSpan ℚ (residualProjection ℚ (Fin 0) (allPairs ℚ (Fin 0))) = residual ℚ (Fin 0) :=
  orbitSpan_allPairs ℚ _

end

open Lean Elab Command in
run_cmd do
  let env ← Lean.getEnv
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  let declarations := [
      `HodgeConjecture.ProjectiveToric.semigroup,
      `HodgeConjecture.ProjectiveToric.generator,
      `HodgeConjecture.ProjectiveToric.degree,
      `HodgeConjecture.ProjectiveToric.degree_generator,
      `HodgeConjecture.ProjectiveToric.finiteGeneration,
      `HodgeConjecture.ProjectiveToric.uniqueSums,
      `HodgeConjecture.ProjectiveToric.degree_zero,
      `HodgeConjecture.ProjectiveToric.CoordinateRing,
      `HodgeConjecture.ProjectiveToric.coordinateRing_isDomain,
      `HodgeConjecture.ProjectiveToric.grading,
      `HodgeConjecture.ProjectiveToric.coordinate,
      `HodgeConjecture.ProjectiveToric.coordinate_mem,
      `HodgeConjecture.ProjectiveToric.model,
      `HodgeConjecture.ProjectiveToric.structureMap,
      `HodgeConjecture.ProjectiveToric.finiteType,
      `HodgeConjecture.ProjectiveToric.coordinates_surjective,
      `HodgeConjecture.ProjectiveToric.constants_bijective,
      `HodgeConjecture.ProjectiveToric.proper_over_zero,
      `HodgeConjecture.ProjectiveToric.proper,
      `HodgeConjecture.ProjectiveToric.evaluate,
      `HodgeConjecture.ProjectiveToric.evaluate_coordinate,
      `HodgeConjecture.ProjectiveToric.coordinate_ne_zero,
      `HodgeConjecture.ProjectiveToric.zeroPrime,
      `HodgeConjecture.ProjectiveToric.zeroPrime_generic,
      `HodgeConjecture.ProjectiveToric.zeroPrime_mem_basicOpen_iff,
      `HodgeConjecture.ProjectiveToric.dense_of_mem_zeroPrime,
      `HodgeConjecture.ProjectiveToric.zeroPrime_mem_coordinate,
      `HodgeConjecture.ProjectiveToric.nonempty_coordinate,
      `HodgeConjecture.ProjectiveToric.dense_coordinate,
      `HodgeConjecture.ProjectiveToric.dominant_coordinate,
      `HodgeConjecture.ProjectiveToric.dense_all_coordinates,
      `HodgeConjecture.DiagonalWeights.weight,
      `HodgeConjecture.DiagonalWeights.weight_self,
      `HodgeConjecture.DiagonalWeights.weight_eq_zero_iff,
      `HodgeConjecture.DiagonalWeights.weight_eq_weight_iff_of_ne,
      `HodgeConjecture.DiagonalWeights.weight_injOn,
      `HodgeConjecture.DiagonalWeights.eval_weight,
      `HodgeConjecture.DiagonalWeights.sum_weight,
      `HodgeConjecture.DiagonalWeights.expand,
      `HodgeConjecture.DiagonalWeights.mem_span_weight_iff,
      `HodgeConjecture.DiagonalToric.variety,
      `HodgeConjecture.DiagonalToric.Ring,
      `HodgeConjecture.DiagonalToric.grades,
      `HodgeConjecture.DiagonalToric.Lattice,
      `HodgeConjecture.DiagonalToric.entry,
      `HodgeConjecture.DiagonalToric.entry_mem,
      `HodgeConjecture.DiagonalToric.diagonal_eq,
      `HodgeConjecture.DiagonalToric.rectangle,
      `HodgeConjecture.DiagonalToric.opposite,
      `HodgeConjecture.DiagonalToric.evaluate_entry,
      `HodgeConjecture.DiagonalToric.exponent,
      `HodgeConjecture.DiagonalToric.exponent_diagonal,
      `HodgeConjecture.DiagonalToric.exponent_surjective,
      `HodgeConjecture.DiagonalToric.dehom,
      `HodgeConjecture.DiagonalToric.dehom_single,
      `HodgeConjecture.DiagonalToric.dehom_diagonal,
      `HodgeConjecture.DiagonalToric.dehom_zero,
      `HodgeConjecture.DiagonalToric.chartMap,
      `HodgeConjecture.DiagonalToric.chartMap_mk,
      `HodgeConjecture.DiagonalToric.chartMap_injective,
      `HodgeConjecture.DiagonalToric.chartMap_surjective,
      `HodgeConjecture.DiagonalToric.chartEquiv,
      `HodgeConjecture.DiagonalToric.mem_chart_iff,
      `HodgeConjecture.DiagonalToric.torusInclusion,
      `HodgeConjecture.DiagonalToric.torusInclusion_range,
      `HodgeConjecture.DiagonalToric.chartEquiv_entry,
      `HodgeConjecture.DiagonalToric.path_relation,
      `HodgeConjecture.ProjectiveToric.exists_coordinate,
      `HodgeConjecture.DiagonalToric.supported,
      `HodgeConjecture.DiagonalToric.sources,
      `HodgeConjecture.DiagonalToric.targets,
      `HodgeConjecture.DiagonalToric.exists_supported,
      `HodgeConjecture.DiagonalToric.support_rectangular,
      `HodgeConjecture.DiagonalToric.boundary_iff_disjoint,
      `HodgeConjecture.DiagonalToric.no_composable_pair,
      `HodgeConjecture.SplitDiagonalAction.diagonalUnit,
      `HodgeConjecture.SplitDiagonalAction.diagonalUnit_val,
      `HodgeConjecture.SplitDiagonalAction.conjugate,
      `HodgeConjecture.SplitDiagonalAction.conjugate_apply,
      `HodgeConjecture.SplitDiagonalAction.conjugate_entries,
      `HodgeConjecture.SplitDiagonalAction.conjugate_edge,
      `HodgeConjecture.SplitDiagonalAction.conjugate_eq_self_iff,
      `HodgeConjecture.SplitDiagonalAction.flip,
      `HodgeConjecture.SplitDiagonalAction.fixed_iff,
      `HodgeConjecture.SplitDiagonalAction.conjugate_eq_one_iff,
      `HodgeConjecture.SplitDiagonalAction.residual_stable,
      `HodgeConjecture.SplitDiagonalAction.sum_flip_differences,
      `HodgeConjecture.SplitDiagonalAction.residual_fixed_zero,
      `HodgeConjecture.SplitDiagonalAction.orbitSpan,
      `HodgeConjecture.SplitDiagonalAction.conjugate_mem,
      `HodgeConjecture.SplitDiagonalAction.orbitSpan_stable,
      `HodgeConjecture.SplitDiagonalAction.doubleLabel,
      `HodgeConjecture.SplitDiagonalAction.outgoing,
      `HodgeConjecture.SplitDiagonalAction.outgoing_entries,
      `HodgeConjecture.SplitDiagonalAction.isolate_edge,
      `HodgeConjecture.SplitDiagonalAction.edge_mem_orbitSpan_iff,
      `HodgeConjecture.SplitDiagonalAction.residual_le_orbitSpan_iff,
      `HodgeConjecture.SplitDiagonalAction.orbitSpan_residual_iff,
      `HodgeConjecture.SplitDiagonalAction.orbitSpan_allPairs,
      `HodgeConjecture.SplitDiagonalAction.agree_on_orbit_iff,
      `HodgeConjecture.SplitDiagonalAction.allPairs_orbit_entry,
      `HodgeConjecture.SplitDiagonalAction.residual_orbit_entry]
  for name in declarations do
    unless (env.find? name).isSome do
      throwError "Missing declaration {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms.toList do
      unless permitted.contains ax do
        throwError "Unexpected axiom {ax} in {name}"
  logInfo m!"PASS standard axiom boundary on {declarations.length} named declarations"

end
