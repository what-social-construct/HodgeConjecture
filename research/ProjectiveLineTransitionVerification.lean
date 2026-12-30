-- Load the imported proof bodies for the dependency checks below.
import HodgeConjecture.MathlibCompat.DeclarationDependencies
import HodgeConjecture.Realization.ProjectiveLineTransitionComparison
import Lean.Util.CollectAxioms

/-! The same transition, including its orientation, in both Chern images. -/

set_option autoImplicit false

noncomputable section

open HodgeConjecture CategoryTheory AlgebraicGeometry
open ProjectiveLineTransition ProjectiveLineDeRham EtaleLine EtaleTate EtaleRuling
open ProjectiveLineCycles SchemeCycles

attribute [local instance] EtaleCohomology.smallGrothendieck

example : TransitionPicard ℂ ≃+ Sheaf.H.{1} (smallUnits (projectiveLine ℂ)) 1 :=
  smallClutchEquiv

example : clutchUnit.ker = (chartCoboundary ℂ).range := ker_clutchUnit

example : clutchEquiv (transitionClass ℂ (Additive.ofMul (LaurentDeRham.variableUnit ℂ))) =
    hyperplane :=
  clutchEquiv_generator

example (j : ℤ) : schemeResidueEquiv ℂ (schemeChern (powers j)) = (j : ℂ) := by
  rw [schemeChern_residue, AddEquiv.symm_apply_apply]

example : schemeChern generator = schemeOverlapClass ℂ (LaurentDeRham.dlogT ℂ) :=
  schemeChern_generator.trans (schemeOverlapClass_dlogT ℂ).symm

variable (ℓ : ℕ) [Fact ℓ.Prime]

example (n : ℕ) : (etaleChern ℓ generator).val n =
    clutchAt ℓ n (kummerUnits pG ℓ n coordinate) := by
  rw [etaleChern_generator, integralHyperplane_clutch]

example (n : ℕ) (j : ℤ) : (etaleChern ℓ (powers j)).val n = 0 ↔ (ℓ : ℤ) ^ n ∣ j := by
  rw [etaleChern_stage_zero_iff, AddEquiv.symm_apply_apply]

example : Function.Injective (etaleChern ℓ) := etaleChern_injective ℓ

example (x : TransitionPicard ℂ) :
    (chernEquiv ℓ ⟨schemeChern x, x, rfl⟩).val = etaleChern ℓ x :=
  chernEquiv_apply ℓ x

example (z : ChowGroup (dimensionFunction ℂ) 0) :
    (chernEquiv ℓ ⟨ProjectiveLineSchemeCycleClass.integralCycleClass ℂ z,
      chowTransition z, schemeChern_chow z⟩).val =
      integralChowDegree ℂ z • integralHyperplane ℓ :=
  chernEquiv_chow ℓ z

example :
    let u := etaleChern ℓ (chowTransition (ProjectiveLineCycleClass.integralInfinityClass ℂ))
    integralPull ℓ 2 (projectiveLineProductSnd ℂ) u -
      integralPull ℓ 2 (projectiveLineProductFst ℂ) u = integralCycle ℓ :=
  infinity_signed ℓ

end

open Lean Elab Command in
run_cmd do
  let env ← Lean.getEnv
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  for decl in [
      `HodgeConjecture.EtaleLine.boundary_difference,
      `HodgeConjecture.EtaleLine.units_boundary_surjective,
      `HodgeConjecture.ProjectiveLineTransition.restrict_zero,
      `HodgeConjecture.ProjectiveLineTransition.restrict_infinity,
      `HodgeConjecture.ProjectiveLineTransition.chartCoboundary_eq,
      `HodgeConjecture.ProjectiveLineTransition.clutchUnit,
      `HodgeConjecture.ProjectiveLineTransition.clutchUnit_apply,
      `HodgeConjecture.ProjectiveLineTransition.clutchUnit_surjective,
      `HodgeConjecture.ProjectiveLineTransition.ker_clutchUnit,
      `HodgeConjecture.ProjectiveLineTransition.clutchEquiv,
      `HodgeConjecture.ProjectiveLineTransition.clutchEquiv_transitionClass,
      `HodgeConjecture.ProjectiveLineTransition.smallClutchEquiv,
      `HodgeConjecture.ProjectiveLineTransition.generator,
      `HodgeConjecture.ProjectiveLineTransition.powers_bijective,
      `HodgeConjecture.ProjectiveLineTransition.powers,
      `HodgeConjecture.ProjectiveLineTransition.powers_apply,
      `HodgeConjecture.ProjectiveLineTransition.residue_powers,
      `HodgeConjecture.ProjectiveLineTransition.deRham_injective,
      `HodgeConjecture.ProjectiveLineTransition.clutchEquiv_generator,
      `HodgeConjecture.ProjectiveLineTransition.schemeChern,
      `HodgeConjecture.ProjectiveLineTransition.schemeChern_generator,
      `HodgeConjecture.ProjectiveLineTransition.schemeChern_injective,
      `HodgeConjecture.ProjectiveLineTransition.schemeChern_residue,
      `HodgeConjecture.ProjectiveLineTransition.etaleChern,
      `HodgeConjecture.ProjectiveLineTransition.etaleChern_transitionClass,
      `HodgeConjecture.ProjectiveLineTransition.etaleChern_generator,
      `HodgeConjecture.ProjectiveLineTransition.etaleChern_powers,
      `HodgeConjecture.ProjectiveLineTransition.etaleChern_stage,
      `HodgeConjecture.ProjectiveLineTransition.etaleChern_stage_zero_iff,
      `HodgeConjecture.ProjectiveLineTransition.etaleChern_injective,
      `HodgeConjecture.ProjectiveLineTransition.chernEquiv,
      `HodgeConjecture.ProjectiveLineTransition.chernEquiv_apply,
      `HodgeConjecture.ProjectiveLineTransition.chernEquiv_dlogT,
      `HodgeConjecture.ProjectiveLineTransition.chowTransition,
      `HodgeConjecture.ProjectiveLineTransition.chowTransition_infinity,
      `HodgeConjecture.ProjectiveLineTransition.chowTransition_surjective,
      `HodgeConjecture.ProjectiveLineTransition.schemeChern_chow,
      `HodgeConjecture.ProjectiveLineTransition.etaleChern_chow,
      `HodgeConjecture.ProjectiveLineTransition.chernEquiv_chow,
      `HodgeConjecture.ProjectiveLineTransition.infinity_signed] do
    unless (env.find? decl).isSome do throwError "Missing declaration {decl}"
    let axioms ← Lean.collectAxioms decl
    for a in axioms.toList do
      unless permitted.contains a do throwError "Unexpected axiom {a} in {decl}"
    logInfo m!"PASS {decl} with {axioms.toList}"
  for imported in env.header.modules do
    if (`HodgeConjecture).isPrefixOf imported.module then
      unless imported.importAll && imported.hasData do
        throwError "Private bodies unavailable for {imported.module}"
  let checks : List (Name × List Name) := [
    (`HodgeConjecture.ProjectiveLineTransition.smallClutchEquiv,
      [`HodgeConjecture.ProjectiveLineTransition.ker_clutchUnit,
       `HodgeConjecture.ProjectiveLineTransition.chartCoboundary_eq,
       `HodgeConjecture.ProjectiveLineTransition.restrict_zero,
       `HodgeConjecture.ProjectiveLineTransition.restrict_infinity,
       `HodgeConjecture.EtaleLine.boundary_zero,
       `HodgeConjecture.EtaleLine.boundary_difference,
       `HodgeConjecture.EtaleLine.units_boundary_surjective,
       `HodgeConjecture.EtaleLine.chart_subsingleton]),
    (`HodgeConjecture.ProjectiveLineTransition.etaleChern_transitionClass,
      [`HodgeConjecture.EtaleRuling.kummer_clutch, `HodgeConjecture.EtaleTate.kummer_precomp]),
    (`HodgeConjecture.ProjectiveLineTransition.chernEquiv_dlogT,
      [`HodgeConjecture.ProjectiveLineTransition.schemeChern_injective,
       `HodgeConjecture.ProjectiveLineTransition.etaleChern_injective,
       `HodgeConjecture.ProjectiveLineTransition.clutchEquiv_generator,
       `HodgeConjecture.ProjectiveLineDeRham.schemeOverlapClass_dlogT,
       `HodgeConjecture.ProjectiveLineDeRham.cechResidue_chernCoordinate,
       `HodgeConjecture.EtaleRuling.laurent_unit,
       `HodgeConjecture.EtaleLine.hyperplane_order]),
    (`HodgeConjecture.ProjectiveLineTransition.chernEquiv_chow,
      [`HodgeConjecture.ProjectiveLineSchemeCycleClass.integralCycleClass,
       `HodgeConjecture.ProjectiveLineTransition.schemeChern_chow,
       `HodgeConjecture.ProjectiveLineTransition.etaleChern_chow,
       `HodgeConjecture.ProjectiveLineCycles.integralDegree_principalRelation]),
    (`HodgeConjecture.ProjectiveLineTransition.infinity_signed,
      [`HodgeConjecture.ProjectiveLineTransition.chowTransition_infinity,
       `HodgeConjecture.ProjectiveLineCycleClass.integralChowDegree_infinity,
       `HodgeConjecture.ProjectiveLineTransition.etaleChern_generator,
       `HodgeConjecture.EtaleRuling.integralCycle])]
  for (endpoint, required) in checks do
    let deps := HodgeConjecture.Research.declarationDependencies env endpoint
    for d in required do
      unless deps.contains d do throwError "Missing dependency {d} for {endpoint}"
    for d in [`HodgeConjecture.EtaleLine.LineBound, `HodgeConjecture.QuadricEtale.QuadricBound,
        `HodgeConjecture.EtaleRuling.kummerChart, `HodgeConjecture.EtaleRuling.lineKernel_card] do
      unless (env.find? d).isSome do throwError "Unknown declaration {d}"
      if deps.contains d then throwError "Unexpected counting assumption {d} for {endpoint}"
    logInfo m!"Verified proof dependencies for {endpoint}"
