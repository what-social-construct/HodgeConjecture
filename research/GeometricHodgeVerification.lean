module

public import HodgeConjecture.Realization.GeometricHodgeBridge
public import HodgeConjecture.Realization.RestrictedHodgeVariations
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

-- The reverse inclusion can fail even though a one-sided cover is enough
-- for vanishing on residual combinations landing in the prescribed target.
example (L : EndAlgebra ℚ (Fin 2) →ₗ[ℚ] ℚ) :
    ∀ x ∈ residual ℚ (Fin 2), L x ∈ (⊥ : Submodule ℚ ℚ) →
      obstruction ℚ (0 : Module.End ℚ ℚ) L x = 0 :=
  (le_range_iff_on_target ℚ (0 : Module.End ℚ ℚ) L ⊥ bot_le
    (by simp)).mp bot_le

-- With no vanishing summands, the cover itself must already realize the target.
open LinearMap in
example {A V : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup V] [Module ℚ V]
    (cl : A →ₗ[ℚ] V) (E : Submodule ℚ V)
    (S : Empty → Module.End ℚ V)
    (hc : E ≤ range cl ⊔ ⨆ i, ker (S i)) : E ≤ range cl := by
  apply (ResidualTransport.le_range_iff_projected_kernels
    (F := fun _ : Empty ↦ V) (S := S) (p := fun _ ↦ 0) (q := fun _ ↦ 0)
    hc (by simp) (by simp) (by simp) (by simp)).mpr
  simp

-- A linear filtration test, independent of any variety. The two generators
-- both fail it. The correction kills one and sends the other to their difference.
open RestrictedVariations in
example :
    let w : (ℚ × ℚ) →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ
    let r : ℚ →ₗ[ℚ] ℚ × ℚ := LinearMap.inl ℚ ℚ ℚ
    let F := fun _ : ℤ ↦ LinearMap.ker (RationalComplexification.map w)
    let E := HodgeFiltration.rationalHodgeClasses F 1
    ((1, 0) : ℚ × ℚ) ∉ E ∧ ((0, 1) : ℚ × ℚ) ∉ E ∧
      correct w r (1, 0) = 0 ∧ correct w r (0, 1) = (-1, 1) ∧
      (⊤ : Submodule ℚ (ℚ × ℚ)).map (correct w r) = E := by
  intro w r F E
  have he : E = LinearMap.ker w := by
    ext x
    change x ∈ HodgeFiltration.rationalHodgeClasses F 1 ↔ _
    rw [HodgeFiltration.mem_rationalHodgeClasses_iff]
    change RationalComplexification.embedding _ x ∈
      LinearMap.ker (RationalComplexification.map w) ↔ _
    rw [LinearMap.mem_ker, RationalComplexification.map_embedding, LinearMap.mem_ker]
    exact map_eq_zero_iff (RationalComplexification.embedding ℚ)
      (RationalComplexification.embedding_injective ℚ)
  have hr : SectionOn w r ⊤ := by
    intro x _
    exact ⟨by simp, by simp [w, r]⟩
  rw [he, map_correct w r hr, top_inf_eq]
  simp [correct_apply, w, r, LinearMap.mem_ker]

-- The corrected lifts can be tested with any section, and a section
-- exists independently of the cycle map.
open GeometricHodge RestrictedVariations in
example {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) (d p : ℕ)
    [SmoothOfRelativeDimension d f] [IsNoetherian X] [LocallyOfFiniteType f]
    (cl : GeometricHodge.Chow f d p →ₗ[ℚ] Betti f p)
    {B : Submodule ℚ (Betti f p)} (hb : B ≤ LinearMap.range cl)
    (ht : B ≤ hodgeClasses f d p) (L : EndAlgebra ℚ (Fin 3) →ₗ[ℚ] Betti f p)
    (hc : hodgeClasses f d p ≤ B ⊔ (residual ℚ (Fin 3)).map L) :
    At f d p cl ↔ ∀ r, SectionOn (filtrationReading f d p) r ((residual ℚ (Fin 3)).map L) →
      Vanishes ℚ cl ((correct (filtrationReading f d p) r).comp L) := by
  constructor
  · exact fun h r hr ↦ (at_iff_corrected_edges cl hb ht ℚ L hc r hr).mp h
  · intro h
    obtain ⟨r, hr⟩ := exists_section (filtrationReading f d p) ((residual ℚ (Fin 3)).map L)
    exact (at_iff_corrected_edges cl hb ht ℚ L hc r hr).mpr (h r hr)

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
      `HodgeConjecture.GeometricHodge.statement_iff_mixed_zero,
      `HodgeConjecture.SplitResidualObstruction.covers_iff_map_le,
      `HodgeConjecture.SplitResidualObstruction.map_eq_obstruction_iff,
      `HodgeConjecture.SplitResidualObstruction.le_range_iff_vanishes_of_covers,
      `HodgeConjecture.SplitResidualObstruction.covers_iff_eq_sup,
      `HodgeConjecture.SplitResidualObstruction.le_range_iff_on_target,
      `HodgeConjecture.GeometricHodge.at_iff_projected_kernels,
      `HodgeConjecture.GeometricHodge.at_iff_residual_on_hodge,
      `HodgeConjecture.GeometricHodge.at_iff_offDiagonal_vanishing,
      `HodgeConjecture.GeometricHodge.at_of_invariant_tests,
      `HodgeConjecture.RestrictedVariations.le_iff_of_cover,
      `HodgeConjecture.RestrictedVariations.le_iff_of_fixed,
      `HodgeConjecture.RestrictedVariations.le_iff_dual,
      `HodgeConjecture.RestrictedVariations.SectionOn,
      `HodgeConjecture.RestrictedVariations.exists_section,
      `HodgeConjecture.RestrictedVariations.correct,
      `HodgeConjecture.RestrictedVariations.correct_apply,
      `HodgeConjecture.RestrictedVariations.correct_of_mem_ker,
      `HodgeConjecture.RestrictedVariations.map_correct,
      `HodgeConjecture.RestrictedVariations.le_iff_factor,
      `HodgeConjecture.RestrictedVariations.le_iff_directions,
      `HodgeConjecture.SplitResidualObstruction.le_iff_edge_factor,
      `HodgeConjecture.SplitResidualObstruction.le_iff_corrected_edges,
      `HodgeConjecture.SplitResidualObstruction.vanishes_iff_separating_actions,
      `HodgeConjecture.GeometricHodge.FiltrationQuotient,
      `HodgeConjecture.GeometricHodge.filtrationReading,
      `HodgeConjecture.GeometricHodge.ker_filtrationReading,
      `HodgeConjecture.GeometricHodge.at_iff_restricted_variations,
      `HodgeConjecture.GeometricHodge.at_iff_corrected_directions,
      `HodgeConjecture.GeometricHodge.at_of_reachable_corrections,
      `HodgeConjecture.GeometricHodge.at_iff_edge_factor,
      `HodgeConjecture.GeometricHodge.at_iff_corrected_edges,
      `HodgeConjecture.GeometricHodge.at_iff_corrected_invariance]
  for name in declarations do
    unless (env.find? name).isSome do
      throwError "Missing declaration {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms.toList do
      unless permitted.contains ax do
        throwError "Unexpected axiom {ax} in {name}"
  logInfo m!"PASS standard axiom boundary on {declarations.length} named declarations"

end
