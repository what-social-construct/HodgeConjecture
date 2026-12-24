module

public import HodgeConjecture.Realization.GeometricHodgeBridge
public import HodgeConjecture.Realization.Chow.ToricResidualExclusion
public import HodgeConjecture.Geometry.ProjectiveLineSmooth
public import HodgeConjecture.Realization.DeRham.ProjectiveLineCanonicalComparison
public import HodgeConjecture.Realization.DeRham.ProjectiveLineHodgeCycleClass
public import Lean.Util.CollectAxioms

/-!
# Rational Hodge target and exclusion checks

The projective line test uses surjectivity on the whole Betti group.
It needs no general identification of the holomorphic filtration.
The finite tests distinguish a nonzero correspondence from its image
and keep coverage separate from vanishing.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory HodgeConjecture
open SplitChowCorrespondence SplitResidualProbes SplitDiagonalAction SplitResidualObstruction

section

example : GeometricHodge.At (projectiveLine ℂ ↘ Spec (.of ℂ)) 1 1
    ProjectiveLineCanonicalComparison.cycleClass := by
  intro α _
  let e := ProjectiveLineCanonicalComparison.bettiEquiv 2
  let a := e.symm α
  refine ⟨ProjectiveLineBettiCohomology.h2Equiv a •
    ProjectiveLineBettiCycleClass.rationalInfinityClass, ?_⟩
  exact (congrArg e (ProjectiveLineHodgeCycleClass.infinity_class_witness a)).trans
    (e.apply_symm_apply α)

example : edge ℚ (0 : Fin 2) 1 ≠ 0 := edge_ne_zero ℚ _ _

-- The two signed probes are nonzero Chow classes even on two sheets.
example : quadratic ℚ (0 : Fin 2) 1 ≠ 0 := by
  rw [quadratic_eq ℚ (by decide : (0 : Fin 2) ≠ 1)]
  intro h
  have e := congrArg (fun x ↦ matrixAlgEquiv ℚ (Fin 2) x 1 0) h
  simp only [map_neg, map_add, map_zero, Matrix.neg_apply, Matrix.add_apply, Matrix.zero_apply,
    edge_entries] at e
  simp at e

example : cubic ℚ (0 : Fin 2) 1 ≠ 0 := by
  rw [cubic_eq ℚ (by decide : (0 : Fin 2) ≠ 1)]
  intro h
  have e := congrArg (fun x ↦ matrixAlgEquiv ℚ (Fin 2) x 1 0) h
  simp only [map_sub, map_zero, Matrix.sub_apply, Matrix.zero_apply, edge_entries] at e
  simp at e

example : ToricResidualExclusion.flipCharacter (0 : Fin 2) ≠ 1 :=
  ToricResidualExclusion.flipCharacter_ne_one (by decide : (0 : Fin 2) ≠ 1)

example (L : EndAlgebra ℚ (Fin 1) →ₗ[ℚ] ℚ) :
    Vanishes ℚ (0 : ℚ →ₗ[ℚ] ℚ) L := by
  intro i j hij
  exact (hij (Subsingleton.elim i j)).elim

example : Vanishes ℚ (0 : ℚ →ₗ[ℚ] ℚ) (0 : EndAlgebra ℚ (Fin 2) →ₗ[ℚ] ℚ) ∧
    ¬ Covers ℚ (0 : ℚ →ₗ[ℚ] ℚ) (0 : EndAlgebra ℚ (Fin 2) →ₗ[ℚ] ℚ) ⊤ := by
  refine ⟨zero_vanishes ℚ _ _, ?_⟩
  intro hc
  have h := le_range_of_vanishing ℚ _ _ _ hc (zero_vanishes ℚ _ _)
    (show (1 : ℚ) ∈ (⊤ : Submodule ℚ ℚ) from trivial)
  obtain ⟨x,hx⟩ := h
  exact zero_ne_one hx

end

open Lean Elab Command in
run_cmd do
  let env ← Lean.getEnv
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  let declarations := [
      `HodgeConjecture.GeometricHodge.projectiveSpace,
      `HodgeConjecture.GeometricHodge.projectiveSpaceMap,
      `HodgeConjecture.GeometricHodge.Projective,
      `HodgeConjecture.GeometricHodge.Variety,
      `HodgeConjecture.GeometricHodge.Chow,
      `HodgeConjecture.GeometricHodge.Betti,
      `HodgeConjecture.GeometricHodge.filtration,
      `HodgeConjecture.GeometricHodge.hodgeClasses,
      `HodgeConjecture.GeometricHodge.mem_hodgeClasses_iff,
      `HodgeConjecture.GeometricHodge.At,
      `HodgeConjecture.GeometricHodge.CycleMaps,
      `HodgeConjecture.GeometricHodge.Statement,
      `HodgeConjecture.ClassGraphProjector.comparison,
      `HodgeConjecture.ClassGraphProjector.comparison_apply,
      `HodgeConjecture.ClassGraphProjector.graph_from_complement_zero,
      `HodgeConjecture.ClassGraphProjector.complement_from_graph_apply,
      `HodgeConjecture.ClassGraphProjector.complement_from_graph_zero_iff,
      `HodgeConjecture.ClassGraphProjector.intertwines_iff,
      `HodgeConjecture.ClassGraphProjector.fixed_iff,
      `HodgeConjecture.ClassGraphProjector.rationalHodgeConjectureAt_iff_mixed_zero,
      `HodgeConjecture.SplitDiagonalAction.edge_ne_zero,
      `HodgeConjecture.SplitDiagonalAction.edge_mem_residual,
      `HodgeConjecture.SplitDiagonalAction.vanishes_on_residual_iff_edges,
      `HodgeConjecture.SplitDiagonalAction.vanishes_on_residual_iff_flips,
      `HodgeConjecture.SplitDiagonalAction.vanishes_on_residual_iff_orbit,
      `HodgeConjecture.SplitResidualObstruction.obstruction,
      `HodgeConjecture.SplitResidualObstruction.obstruction_eq_zero_iff,
      `HodgeConjecture.SplitResidualObstruction.Vanishes,
      `HodgeConjecture.SplitResidualObstruction.vanishes_iff_residual,
      `HodgeConjecture.SplitResidualObstruction.vanishes_iff_flips,
      `HodgeConjecture.SplitResidualObstruction.vanishes_iff_orbit,
      `HodgeConjecture.SplitResidualObstruction.Covers,
      `HodgeConjecture.SplitResidualObstruction.le_range_of_vanishing,
      `HodgeConjecture.SplitResidualObstruction.exists_nonzero_edge,
      `HodgeConjecture.SplitResidualObstruction.le_range_iff,
      `HodgeConjecture.SplitResidualObstruction.zero_vanishes,
      `HodgeConjecture.AffineFixedLocus.differenceIdeal,
      `HodgeConjecture.AffineFixedLocus.differenceIdeal_le_ker_iff,
      `HodgeConjecture.AffineFixedLocus.fixed_iff_killed,
      `HodgeConjecture.AffineFixedLocus.inclusion,
      `HodgeConjecture.AffineFixedLocus.inclusion_isClosedImmersion,
      `HodgeConjecture.AffineFixedLocus.inclusion_fixed,
      `HodgeConjecture.AffineFixedLocus.fixed_iff_factors_uniquely,
      `HodgeConjecture.AffineFixedLocus.fixedFork,
      `HodgeConjecture.AffineFixedLocus.fixedForkIsLimit,
      `HodgeConjecture.AffineFixedLocus.isEmpty_of_fixed,
      `HodgeConjecture.MonomialAction.translationIdeal,
      `HodgeConjecture.MonomialAction.translationIdeal_eq_top_iff,
      `HodgeConjecture.MonomialAction.translation_fixed_isEmpty,
      `HodgeConjecture.DiagonalToric.not_mem_chart_of_translation_fixed,
      `HodgeConjecture.DiagonalToric.simultaneous_fixed_isEmpty,
      `HodgeConjecture.ToricResidualExclusion.flipCharacter,
      `HodgeConjecture.ToricResidualExclusion.flipCharacter_ne_one,
      `HodgeConjecture.ToricResidualExclusion.flipAction,
      `HodgeConjecture.ToricResidualExclusion.flip_edge,
      `HodgeConjecture.ToricResidualExclusion.Support,
      `HodgeConjecture.ToricResidualExclusion.edge_fixed,
      `HodgeConjecture.ToricResidualExclusion.edge_on_boundary,
      `HodgeConjecture.ToricResidualExclusion.vanishes_of_composable,
      `HodgeConjecture.ToricResidualExclusion.vanishes_of_orbit,
      `HodgeConjecture.DiagonalToric.neg_weight,
      `HodgeConjecture.DiagonalToric.transposeMonoid,
      `HodgeConjecture.DiagonalToric.transposeMonoid_generator,
      `HodgeConjecture.DiagonalToric.transposeMonoid_twice,
      `HodgeConjecture.DiagonalToric.gradedTranspose,
      `HodgeConjecture.DiagonalToric.gradedTranspose_single,
      `HodgeConjecture.DiagonalToric.gradedTranspose_entry,
      `HodgeConjecture.DiagonalToric.gradedTranspose_twice,
      `HodgeConjecture.DiagonalToric.transpose_irrelevant_le,
      `HodgeConjecture.DiagonalToric.transpose,
      `HodgeConjecture.DiagonalToric.transpose_twice,
      `HodgeConjecture.DiagonalToric.transposeIso,
      `HodgeConjecture.DiagonalToric.supported_transpose,
      `HodgeConjecture.DiagonalToric.meets_chart_of_transpose_pair,
      `HodgeConjecture.DiagonalToric.meets_chart_of_transpose,
      `HodgeConjecture.DiagonalToric.disjoint_transpose_of_boundary,
      `HodgeConjecture.DiagonalToric.disjoint_transpose_of_translation_fixed,
      `HodgeConjecture.SplitChowTranspose.reverseMap,
      `HodgeConjecture.SplitChowTranspose.reverse_entries,
      `HodgeConjecture.SplitChowTranspose.reverse_matrix,
      `HodgeConjecture.SplitChowTranspose.reverse_reverse,
      `HodgeConjecture.SplitChowTranspose.reverse_mul,
      `HodgeConjecture.SplitChowTranspose.reverse_mem_residual,
      `HodgeConjecture.SplitChowTranspose.reverse_edge,
      `HodgeConjecture.SplitChowTranspose.reverse_quadratic,
      `HodgeConjecture.SplitChowTranspose.reverse_cubic,
      `HodgeConjecture.ToricResidualExclusion.locus,
      `HodgeConjecture.ToricResidualExclusion.MeetsTranspose,
      `HodgeConjecture.ToricResidualExclusion.meetsTranspose_of_reparametrization,
      `HodgeConjecture.ToricResidualExclusion.flip_reverse_edge,
      `HodgeConjecture.ToricResidualExclusion.probe_disjoint,
      `HodgeConjecture.ToricResidualExclusion.probe_vanishes,
      `HodgeConjecture.ToricResidualExclusion.quadratic_vanishes,
      `HodgeConjecture.ToricResidualExclusion.cubic_vanishes,
      `HodgeConjecture.ToricResidualExclusion.vanishes_of_transpose,
      `HodgeConjecture.ToricResidualExclusion.meetsTranspose_iff_vanishes,
      `HodgeConjecture.GeometricHodge.model,
      `HodgeConjecture.GeometricHodge.at_iff_model,
      `HodgeConjecture.GeometricHodge.at_iff_cycle,
      `HodgeConjecture.GeometricHodge.Counterexample,
      `HodgeConjecture.GeometricHodge.at_iff_no_counterexample,
      `HodgeConjecture.GeometricHodge.at_iff_mixed_zero,
      `HodgeConjecture.GeometricHodge.counterexample_forces_edge,
      `HodgeConjecture.GeometricHodge.at_of_offDiagonal_vanishing,
      `HodgeConjecture.GeometricHodge.counterexample_on_boundary,
      `HodgeConjecture.GeometricHodge.at_of_opposite_support,
      `HodgeConjecture.GeometricHodge.at_of_transpose_intersection,
      `HodgeConjecture.GeometricHodge.counterexample_forces_separation,
      `HodgeConjecture.GeometricHodge.statement_iff_forFamily,
      `HodgeConjecture.GeometricHodge.statement_iff_no_counterexample,
      `HodgeConjecture.GeometricHodge.statement_iff_mixed_zero]
  for name in declarations do
    unless (env.find? name).isSome do
      throwError "Missing declaration {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms.toList do
      unless permitted.contains ax do
        throwError "Unexpected axiom {ax} in {name}"
  logInfo m!"PASS standard axiom boundary on {declarations.length} named declarations"

end
