module

public import HodgeConjecture.Geometry.DiagonalActionPoints
public import HodgeConjecture.Geometry.DiagonalOrbitBoundary
public import Lean.Util.CollectAxioms

/-!
# Checks for the normal projective diagonal model and the torus action

From the repository root run
`lake build HodgeConjecture.Geometry.DiagonalActionPoints HodgeConjecture.Geometry.DiagonalOrbitBoundary` and
`lake env lean research/DiagonalSchemeVerification.lean`.

The finite sheet set may be empty. A chosen sheet supplies the chart
on which the action extends multiplication. A group acting on the sheet
set can act by relabeling, without any transitivity assumption.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open HodgeConjecture AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeConjecture.DiagonalToric

example : IsIntegrallyClosed (DiagonalToric.Ring ℚ (Fin 0)) :=
  ring_isIntegrallyClosed ℚ _

example (x : variety ℚ (Fin 2)) :
    IsDomain ((variety ℚ (Fin 2)).presheaf.stalk x) ∧
    IsIntegrallyClosed ((variety ℚ (Fin 2)).presheaf.stalk x) :=
  normal ℚ _ x

variable {I : Type} [DecidableEq I]

example : IsPullback (parameter ℚ I) (projection ℚ I) (torusBase ℚ I)
    (ProjectiveToric.structureMap DiagonalWeights.weight ℚ) :=
  family_isPullback ℚ I

example (Y : Scheme.{0}) (x : Y ⟶ variety ℚ I) :
    actOn (x ≫ ProjectiveToric.structureMap DiagonalWeights.weight ℚ ≫ identityPoint ℚ I)
      x (by rw [Category.assoc, Category.assoc, identityPoint_base, Category.comp_id]) = x :=
  actOn_identity x

example {G : Type} [Group G] (ρ : G →* Equiv.Perm I) :
    G →* CategoryTheory.Aut (variety ℚ I) :=
  (relabelAction ℚ I).comp ρ

example [Fintype I] (b : I) :
    chartFamily ℚ b ≫ universalAction ℚ I = multiply ℚ I ≫ torusInclusion ℚ b :=
  chartFamily_action ℚ b

-- The transitive permutation group exchanges the two orientations.
example (x : variety ℚ (Fin 2)) :
    x ∈ Proj.basicOpen (grades ℚ (Fin 2)) (entry ℚ 0 0) ↔
      ∀ e : Equiv.Perm (Fin 2), supported ℚ x (e 0) (e 1) :=
  mem_chart_iff_pair_orbit ℚ (MonoidHom.id (Equiv.Perm (Fin 2)))
    (fun i j ↦ ⟨Equiv.swap i j, Equiv.swap_apply_left _ _⟩) 0 x 0 1

example [Fintype I] (b : I) {Y : Scheme.{0}} (f : Y ⟶ variety ℚ I)
    (h : ∀ e : Equiv.Perm I, f ≫ relabel ℚ e = f) :
    ∃! t : Y ⟶ torus ℚ I, t ≫ torusInclusion ℚ b = f :=
  fixed_factors_uniquely ℚ (MonoidHom.id (Equiv.Perm I))
    (fun i j ↦ ⟨Equiv.swap i j, Equiv.swap_apply_left _ _⟩) b f h

end

open Lean Elab Command in
run_cmd do
  let env ← Lean.getEnv
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  let declarations := [
      `HodgeConjecture.MonomialAction.characterPushout,
      `HodgeConjecture.MonomialAction.characterPullback,
      `HodgeConjecture.MonomialAction.projMap_forget,
      `HodgeConjecture.MonomialAction.forget_identity,
      `HodgeConjecture.MonomialAction.forget_product,
      `HodgeConjecture.MonomialAction.forget_outer_action,
      `HodgeConjecture.MonomialAction.forget_outer_product,
      `HodgeConjecture.DiagonalToric.actOn,
      `HodgeConjecture.DiagonalToric.actOn_base,
      `HodgeConjecture.DiagonalToric.actOn_eq,
      `HodgeConjecture.DiagonalToric.identityPoint_base,
      `HodgeConjecture.DiagonalToric.actOn_identity,
      `HodgeConjecture.DiagonalToric.multiply_base,
      `HodgeConjecture.DiagonalToric.actOn_product,
      `HodgeConjecture.DiagonalToric.ring_isIntegrallyClosed,
      `HodgeConjecture.DiagonalToric.away_isIntegrallyClosed,
      `HodgeConjecture.DiagonalToric.entryChart_isIntegrallyClosed,
      `HodgeConjecture.DiagonalToric.stalk_isDomain,
      `HodgeConjecture.DiagonalToric.stalk_isIntegrallyClosed,
      `HodgeConjecture.DiagonalToric.normal,
      `HodgeConjecture.DiagonalToric.boundary_orbit_separates,
      `HodgeConjecture.DiagonalToric.mem_chart_iff_pair_orbit,
      `HodgeConjecture.DiagonalToric.mem_chart_of_stable_support,
      `HodgeConjecture.DiagonalToric.mem_chart_of_fixed,
      `HodgeConjecture.DiagonalToric.fixed_factors_uniquely,
      `HodgeConjecture.DiagonalToric.relabel_weight,
      `HodgeConjecture.DiagonalToric.relabel_lattice_iff,
      `HodgeConjecture.DiagonalToric.relabel_unequal_iff,
      `HodgeConjecture.DiagonalToric.relabelMonoid,
      `HodgeConjecture.DiagonalToric.relabel_generator,
      `HodgeConjecture.DiagonalToric.gradedRelabel,
      `HodgeConjecture.DiagonalToric.gradedRelabel_single,
      `HodgeConjecture.DiagonalToric.gradedRelabel_entry,
      `HodgeConjecture.DiagonalToric.gradedRelabel_one,
      `HodgeConjecture.DiagonalToric.gradedRelabel_comp,
      `HodgeConjecture.DiagonalToric.relabelRing,
      `HodgeConjecture.DiagonalToric.relabel_irrelevant_le,
      `HodgeConjecture.DiagonalToric.relabel,
      `HodgeConjecture.DiagonalToric.relabel_one,
      `HodgeConjecture.DiagonalToric.relabel_comp,
      `HodgeConjecture.DiagonalToric.relabelIso,
      `HodgeConjecture.DiagonalToric.relabelAction,
      `HodgeConjecture.DiagonalToric.preimage_entry,
      `HodgeConjecture.DiagonalToric.preimage_diagonal,
      `HodgeConjecture.DiagonalToric.supported_relabel,
      `HodgeConjecture.DiagonalToric.relabel_act,
      `HodgeConjecture.DiagonalToric.slack_nonneg,
      `HodgeConjecture.DiagonalToric.sum_exponent_zero,
      `HodgeConjecture.DiagonalToric.mem_semigroup_iff,
      `HodgeConjecture.DiagonalToric.slackMap,
      `HodgeConjecture.DiagonalToric.slackMap_apply,
      `HodgeConjecture.DiagonalToric.slackMap_injective,
      `HodgeConjecture.DiagonalToric.slackMap_saturated,
      `HodgeConjecture.DiagonalToric.Characters,
      `HodgeConjecture.DiagonalToric.torus,
      `HodgeConjecture.DiagonalToric.torusBase,
      `HodgeConjecture.DiagonalToric.family,
      `HodgeConjecture.DiagonalToric.parameter,
      `HodgeConjecture.DiagonalToric.projection,
      `HodgeConjecture.DiagonalToric.family_isPullback,
      `HodgeConjecture.DiagonalToric.universalAction,
      `HodgeConjecture.DiagonalToric.universalAction_base,
      `HodgeConjecture.DiagonalToric.action,
      `HodgeConjecture.DiagonalToric.family_action,
      `HodgeConjecture.DiagonalToric.action_base,
      `HodgeConjecture.DiagonalToric.torusSquare,
      `HodgeConjecture.DiagonalToric.first,
      `HodgeConjecture.DiagonalToric.second,
      `HodgeConjecture.DiagonalToric.torusSquare_isPullback,
      `HodgeConjecture.DiagonalToric.multiply,
      `HodgeConjecture.DiagonalToric.identityPoint,
      `HodgeConjecture.DiagonalToric.action_identity,
      `HodgeConjecture.DiagonalToric.triple_isPullback,
      `HodgeConjecture.DiagonalToric.action_associative,
      `HodgeConjecture.DiagonalToric.action_preimage_entry,
      `HodgeConjecture.DiagonalToric.chartFamily,
      `HodgeConjecture.DiagonalToric.chartFamily_fst,
      `HodgeConjecture.DiagonalToric.chartFamily_snd,
      `HodgeConjecture.DiagonalToric.chartFamily_action,
      `HodgeConjecture.DiagonalToric.action_restrict,
      `HodgeConjecture.MonomialChart.specToProj,
      `HodgeConjecture.MonomialChart.specToProj_comp_map,
      `HodgeConjecture.MonomialChart.mapDomain_coordinate,
      `HodgeConjecture.MonomialChart.torusMap,
      `HodgeConjecture.MonomialChart.translate,
      `HodgeConjecture.MonomialChart.translate_single,
      `HodgeConjecture.MonomialChart.translate_id,
      `HodgeConjecture.MonomialChart.mapDomain_gradedMap,
      `HodgeConjecture.MonomialChart.gradedMap_coordinate,
      `HodgeConjecture.MonomialChart.specToProj_eq_torusMap,
      `HodgeConjecture.MonomialChart.torusMap_projMap,
      `HodgeConjecture.DiagonalToric.torusMap_eq_torusInclusion,
      `HodgeConjecture.DiagonalToric.torusInclusion_act,
      `HodgeConjecture.LocalPullback.of_cover,
      `HodgeConjecture.MonomialAction.scale,
      `HodgeConjecture.MonomialAction.scale_single,
      `HodgeConjecture.MonomialAction.grades,
      `HodgeConjecture.MonomialAction.gradedMap,
      `HodgeConjecture.MonomialAction.gradedMap_single,
      `HodgeConjecture.MonomialAction.irrelevant_le,
      `HodgeConjecture.MonomialAction.projMap,
      `HodgeConjecture.MonomialAction.gradedMap_id,
      `HodgeConjecture.MonomialAction.transport,
      `HodgeConjecture.MonomialAction.gradedMap_comp,
      `HodgeConjecture.MonomialAction.projMap_id,
      `HodgeConjecture.MonomialAction.projMap_comp,
      `HodgeConjecture.MonomialAction.act,
      `HodgeConjecture.MonomialAction.act_mul,
      `HodgeConjecture.MonomialAction.act_one,
      `HodgeConjecture.MonomialAction.automorphism,
      `HodgeConjecture.MonomialAction.act_natural,
      `HodgeConjecture.MonomialAction.preimage_monomial,
      `HodgeConjecture.MonomialAction.universal,
      `HodgeConjecture.MonomialAction.universal_single,
      `HodgeConjecture.MonomialAction.actionMap,
      `HodgeConjecture.MonomialAction.universal_specialization,
      `HodgeConjecture.MonomialAction.projMap_toBase,
      `HodgeConjecture.MonomialAction.counit,
      `HodgeConjecture.MonomialAction.counit_single,
      `HodgeConjecture.MonomialAction.coproduct,
      `HodgeConjecture.MonomialAction.coproduct_single,
      `HodgeConjecture.MonomialAction.unit_law,
      `HodgeConjecture.MonomialAction.associativity_law,
      `HodgeConjecture.MonomialAction.onChart,
      `HodgeConjecture.MonomialAction.onChart_mk,
      `HodgeConjecture.MonomialAction.onChart_square,
      `HodgeConjecture.MonomialAction.toBase,
      `HodgeConjecture.MonomialAction.inclusion,
      `HodgeConjecture.MonomialAction.gradedMap_base,
      `HodgeConjecture.MonomialAction.gradedMap_base_coord,
      `HodgeConjecture.MonomialAction.chartChange,
      `HodgeConjecture.MonomialAction.chartChange_normalize,
      `HodgeConjecture.MonomialAction.chart_square,
      `HodgeConjecture.MonomialAction.cover,
      `HodgeConjecture.MonomialAction.inclusion_toBase,
      `HodgeConjecture.MonomialAction.chart_baseChange,
      `HodgeConjecture.MonomialAction.isPullback,
      `HodgeConjecture.MonomialChart.divide,
      `HodgeConjecture.MonomialChart.divide_one,
      `HodgeConjecture.MonomialChart.divide_mul,
      `HodgeConjecture.MonomialChart.dehomogenize,
      `HodgeConjecture.MonomialChart.dehomogenize_of_mem,
      `HodgeConjecture.MonomialChart.dehomogenize_surjective,
      `HodgeConjecture.MonomialChart.dehomogenize_self,
      `HodgeConjecture.MonomialChart.evaluateAway,
      `HodgeConjecture.MonomialChart.evaluateAway_mk,
      `HodgeConjecture.MonomialChart.grades,
      `HodgeConjecture.MonomialChart.chart,
      `HodgeConjecture.MonomialChart.coordinate_mem,
      `HodgeConjecture.MonomialChart.normalize,
      `HodgeConjecture.MonomialChart.normalize_single,
      `HodgeConjecture.MonomialChart.normalize_coordinate,
      `HodgeConjecture.MonomialChart.normalize_surjective,
      `HodgeConjecture.MonomialChart.lift,
      `HodgeConjecture.MonomialChart.lift_mk,
      `HodgeConjecture.MonomialChart.lift_normalize,
      `HodgeConjecture.MonomialChart.lift_comp_normalize,
      `HodgeConjecture.MonomialChart.lift_unique,
      `HodgeConjecture.MonomialChart.hom_ext,
      `HodgeConjecture.MonomialNormality.comap_mul,
      `HodgeConjecture.MonomialNormality.dvd_of_map_dvd,
      `HodgeConjecture.MonomialNormality.isIntegrallyClosed,
      `HodgeConjecture.MonomialChart.scalar,
      `HodgeConjecture.MonomialChart.scalar_apply,
      `HodgeConjecture.MonomialChart.normalize_factor,
      `HodgeConjecture.MonomialChart.scalar_natural,
      `HodgeConjecture.MonomialChart.chartPushout,
      `HodgeConjecture.MonomialNormality.of_dvd,
      `HodgeConjecture.ProjNormality.dvd_of_val_dvd,
      `HodgeConjecture.ProjNormality.normal,
      `HodgeConjecture.ProjNormality.atPrime_isDomain,
      `HodgeConjecture.ProjNormality.atPrime,
      `HodgeConjecture.ProjNormality.away,
      `HodgeConjecture.ProjNormality.stalk_isDomain,
      `HodgeConjecture.ProjNormality.stalk,
      `HodgeConjecture.MonomialAction.torusMap_toBase,
      `HodgeConjecture.MonomialAction.translate_one,
      `HodgeConjecture.MonomialAction.torusMap_baseChange,
      `HodgeConjecture.MonomialAction.translate_universal,
      `HodgeConjecture.MonomialAction.torusMap_actionMap]
  for name in declarations do
    unless (env.find? name).isSome do
      throwError "Missing declaration {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms.toList do
      unless permitted.contains ax do
        throwError "Unexpected axiom {ax} in {name}"
  logInfo m!"PASS standard axiom boundary on {declarations.length} named declarations"

end
