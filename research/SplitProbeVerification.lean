module

public import HodgeConjecture.Realization.Chow.Examples.SplitProbeRecovery
public import Lean.Util.CollectAxioms
import Mathlib.Tactic.NormNum

/-!
Regression checks for the two products on finite split Chow correspondences.
From the repository root run
`lake build HodgeConjecture.Realization.Chow.Examples.SplitProbeRecovery`
and `lake env lean research/SplitProbeVerification.lean`.
-/

@[expose] public section

set_option autoImplicit false

section

open HodgeConjecture.SplitResidualProbes HodgeConjecture.SplitChowCorrespondence

-- No choice of a marked sheet enters the construction.
example : (Submodule.span ℚ (wordsTwo ℚ (Fin 0))).map (residualProjection ℚ (Fin 0)) = ⊥ := by
  rw [map_wordsTwo_of_card_ne_two ℚ (I := Fin 0) (by decide), residual_eq_bot]

example : residual ℚ (Fin 1) = ⊥ := residual_eq_bot ℚ

-- In this case both quadratic and unrestricted pure convolution miss a direction.
example : (Submodule.span ℚ (wordsTwo ℚ (Fin 2))).map (residualProjection ℚ (Fin 2)) ≠
    residual ℚ (Fin 2) ∧
    Algebra.adjoin ℚ (Set.range (probe ℚ (I := Fin 2))) ≠ ⊤ := by
  rw [Ne, Ne, map_wordsTwo_eq_residual_iff, adjoin_probes_eq_top_iff]
  decide

-- On three sheets the directed edge is absent from the span but
-- present after projection. The lift uses only its two endpoint loops.
example :
    let e := edge ℚ (0 : Fin 3) 1
    let W := Submodule.span ℚ (wordsTwo ℚ (Fin 3))
    e ∉ W ∧ e - (1 / 2 : ℚ) • (edge ℚ (0 : Fin 3) 0 + edge ℚ (1 : Fin 3) 1) ∈ W ∧
      e ∈ W.map (residualProjection ℚ (Fin 3)) := by
  dsimp only
  have hn : Fintype.card (Fin 3) ≠ 2 := by decide
  rw [← balance_edge, map_wordsTwo_of_card_ne_two ℚ hn]
  refine ⟨fun he ↦ ?_, balance_mem_wordsTwo ℚ hn _, ?_⟩
  · have hh := incidence_eq_of_mem_wordsTwo ℚ he 0 2
    norm_num [incidence_edge] at hh
  · rw [mem_residual_iff]
    intro i
    rw [edge_entries]
    exact ite_eq_right fun h ↦ (by decide : (0 : Fin 3) ≠ 1) (h.1.trans h.2.symm)

end

open Lean Elab Command in
run_cmd do
  let env ← Lean.getEnv
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  let declarations := [
      `HodgeConjecture.SplitResidualProbes.probe_mul_entries,
      `HodgeConjecture.SplitResidualProbes.probe_commutator,
      `HodgeConjecture.SplitResidualProbes.cubic_from_composition,
      `HodgeConjecture.SplitResidualProbes.mixedPairs,
      `HodgeConjecture.SplitResidualProbes.residual_eq_span_mixed,
      `HodgeConjecture.SplitResidualProbes.allPairs,
      `HodgeConjecture.SplitResidualProbes.allPairs_entries,
      `HodgeConjecture.SplitResidualProbes.sum_probe_sq,
      `HodgeConjecture.SplitResidualProbes.allPairs_mul_probe,
      `HodgeConjecture.SplitResidualProbes.probe_mul_allPairs,
      `HodgeConjecture.SplitResidualProbes.edge_from_convolution,
      `HodgeConjecture.SplitResidualProbes.image_allPairs_mem,
      `HodgeConjecture.SplitResidualProbes.eq_top_of_short_words,
      `HodgeConjecture.SplitResidualProbes.adjoin_probes_eq_top,
      `HodgeConjecture.SplitResidualProbes.wordsTwo,
      `HodgeConjecture.SplitResidualProbes.incidence,
      `HodgeConjecture.SplitResidualProbes.incidence_apply,
      `HodgeConjecture.SplitResidualProbes.incidence_edge,
      `HodgeConjecture.SplitResidualProbes.incidence_probe,
      `HodgeConjecture.SplitResidualProbes.incidence_product,
      `HodgeConjecture.SplitResidualProbes.incidence_eq_of_mem_wordsTwo,
      `HodgeConjecture.SplitResidualProbes.wordsTwo_lt_top,
      `HodgeConjecture.SplitResidualProbes.residual_not_le_wordsTwo,
      `HodgeConjecture.SplitResidualProbes.probe_square_pair,
      `HodgeConjecture.SplitResidualProbes.mem_adjoin_probes_pair_iff,
      `HodgeConjecture.SplitResidualProbes.adjoin_probes_lt_top_of_card_two,
      `HodgeConjecture.SplitResidualProbes.extendDiagonal,
      `HodgeConjecture.SplitResidualProbes.diagonalProjection,
      `HodgeConjecture.SplitResidualProbes.residualProjection,
      `HodgeConjecture.SplitResidualProbes.extendDiagonal_eq,
      `HodgeConjecture.SplitResidualProbes.restrict_extend,
      `HodgeConjecture.SplitResidualProbes.diagonalProjection_entries,
      `HodgeConjecture.SplitResidualProbes.diagonalProjection_eq_meet,
      `HodgeConjecture.SplitResidualProbes.residualProjection_entries,
      `HodgeConjecture.SplitResidualProbes.diagonalProjection_idempotent,
      `HodgeConjecture.SplitResidualProbes.residualProjection_idempotent,
      `HodgeConjecture.SplitResidualProbes.projections_complementary,
      `HodgeConjecture.SplitResidualProbes.range_residualProjection,
      `HodgeConjecture.SplitResidualProbes.corner,
      `HodgeConjecture.SplitResidualProbes.point_idempotent,
      `HodgeConjecture.SplitResidualProbes.sum_points,
      `HodgeConjecture.SplitResidualProbes.sum_corners,
      `HodgeConjecture.SplitResidualProbes.sum_double_commutator,
      `HodgeConjecture.SplitResidualProbes.residualProjection_zero_iff,
      `HodgeConjecture.SplitResidualProbes.residualProjection_eq_iff,
      `HodgeConjecture.SplitResidualProbes.commutator_eq_meet,
      `HodgeConjecture.SplitResidualProbes.sum_double_meet,
      `HodgeConjecture.SplitResidualProbes.residual_ext_iff,
      `HodgeConjecture.SplitResidualProbes.balance,
      `HodgeConjecture.SplitResidualProbes.balance_apply,
      `HodgeConjecture.SplitResidualProbes.balance_entries,
      `HodgeConjecture.SplitResidualProbes.incidence_balance,
      `HodgeConjecture.SplitResidualProbes.residualProjection_balance,
      `HodgeConjecture.SplitResidualProbes.balance_edge,
      `HodgeConjecture.SplitResidualProbes.balance_edge_formula,
      `HodgeConjecture.SplitResidualProbes.balance_mem_wordsTwo,
      `HodgeConjecture.SplitResidualProbes.mem_wordsTwo_iff,
      `HodgeConjecture.SplitResidualProbes.balance_unique,
      `HodgeConjecture.SplitResidualProbes.map_wordsTwo_of_card_ne_two,
      `HodgeConjecture.SplitResidualProbes.map_wordsTwo_pair,
      `HodgeConjecture.SplitResidualProbes.map_wordsTwo_eq_residual_iff,
      `HodgeConjecture.SplitResidualProbes.adjoin_probes_eq_top_iff,
      `HodgeConjecture.SplitResidualProbes.residual_lift,
      `HodgeConjecture.SplitResidualProbes.agree_on_residual_iff]
  for name in declarations do
    unless (env.find? name).isSome do
      throwError "Missing declaration {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms.toList do
      unless permitted.contains ax do
        throwError "Unexpected axiom {ax} in {name}"
  logInfo m!"PASS standard axiom boundary on {declarations.length} named declarations"

end
