-- Load the imported proof bodies for the dependency checks below.
import HodgeConjecture.MathlibCompat.DeclarationDependencies
import HodgeConjecture.Realization.ProjectiveLineSignedExtension
import HodgeConjecture.Realization.Etale.PlaneComparison
import Lean.Util.CollectAxioms

/-! The common transition, its Chern images and descent of the signed ruling. -/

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

-- The new coefficient maps agree with the same integral Chern class.
open QuadricEtale PadicQuadratic GaloisDescent
open scoped TensorProduct

example (a : ℂ) (x : TransitionPicard ℂ) :
    schemeExtension (a ⊗ₜ[ℤ] x) = a • schemeChern x :=
  schemeExtension_tmul a x

example (a : ℚ_[ℓ]) (x : TransitionPicard ℂ) :
    etaleExtension ℓ (a ⊗ₜ[ℤ] x) = a ⊗ₜ[ℤ_[ℓ]] etaleChern ℓ x :=
  etaleExtension_tmul ℓ a x

variable (N : Type*) [Field N] [Algebra ℚ_[ℓ] N]

example (a : N) (x : TransitionPicard ℂ) :
    signedExtension ℓ N (a ⊗ₜ[ℤ] x) =
      a ⊗ₜ[ℚ_[ℓ]] aVanishingCycle ℓ (etaleExtension ℓ (1 ⊗ₜ[ℤ] x)) :=
  signedExtension_tmul ℓ N a x

example (x : N ⊗[ℚ_[ℓ]] Surface ℓ) :
    (∃! t, signedExtension ℓ N t = x) ↔
      (QuadricEtale.restrict ℓ).baseChange N x = 0 ∧
      ∀ i j, (pull ℓ 2 (corner i j)).baseChange N x = 0 :=
  signedExtension_iff ℓ N x

example : LinearMap.range (signedExtension ℓ N) =
    LinearMap.ker ((QuadricEtale.restrict ℓ).baseChange N) ↔ RationalCorner ℓ :=
  signedExtension_full_iff ℓ N

example [FiniteDimensional ℚ_[ℓ] N] [IsGalois ℚ_[ℓ] N] (x : N ⊗[ℚ_[ℓ]] Surface ℓ) :
    ((∀ g : N ≃ₐ[ℚ_[ℓ]] N, scalarAction g x = x) ∧
      (QuadricEtale.restrict ℓ).baseChange N x = 0 ∧
      ∀ i j, (pull ℓ 2 (corner i j)).baseChange N x = 0) ↔
    ∃! c : ℚ_[ℓ], tensorInclude (N := N) (K := ℚ_[ℓ]) (c • normalizedCycle ℓ) = x :=
  fixed_signed_iff ℓ N x

example : Module.finrank ℚ_[2] (Coefficients 2) = 2 := finrank_eq_two 2
example : IsGalois ℚ_[ℓ] (Coefficients ℓ) := inferInstance

example : RationalCorner ℓ ↔ ∀ x : Coefficients ℓ ⊗[ℚ_[ℓ]] Surface ℓ,
    (QuadricEtale.restrict ℓ).baseChange (Coefficients ℓ) x = 0 →
    scalarAction (conjugation ℓ) x = -x →
    ∃! c : ℚ_[ℓ], omega ℓ ⊗ₜ[ℚ_[ℓ]] (c • normalizedCycle ℓ) = x :=
  rationalCorner_iff_anti_line ℓ

example : RationalCorner ℓ ↔ ∀ x : Coefficients ℓ ⊗[ℚ_[ℓ]] Surface ℓ,
    (QuadricEtale.restrict ℓ).baseChange (Coefficients ℓ) x = 0 →
    scalarAction (conjugation ℓ) ((QuadricEtale.swap ℓ).baseChange (Coefficients ℓ) x) = x →
    ∃! c : ℚ_[ℓ], omega ℓ ⊗ₜ[ℚ_[ℓ]] (c • normalizedCycle ℓ) = x :=
  rationalCorner_iff_twisted_line ℓ

example : quadraticCycle ℓ ≠ 0 ∧
    scalarAction (conjugation ℓ)
      ((QuadricEtale.swap ℓ).baseChange (Coefficients ℓ) (quadraticCycle ℓ)) = quadraticCycle ℓ ∧
    quadraticCycle ℓ ∉ Set.range
      (tensorInclude (K := ℚ_[ℓ]) (N := Coefficients ℓ) (V := Surface ℓ)) :=
  ⟨quadraticCycle_ne_zero ℓ, quadraticCycle_fixed_not_descended ℓ⟩

-- A compatible obstruction, the combined fixed space and the residual quotient.
open EtaleAdic

example (X : Scheme.{0}) (p : X ⟶ Spec (.of ℂ)) :
    Function.Surjective (integralObstruction ℓ X) :=
  integralObstruction_surjective ℓ p

example (x : Surface ℓ) :
    rationalObstruction ℓ quadric x = 0 ↔ ∀ i j, pull ℓ 2 (corner i j) x = 0 :=
  rationalObstruction_zero_iff ℓ x

example : RationalCorner ℓ ↔ Subsingleton (Tate ℓ (EtaleCohomology.H bigUnits 2 quadric)) :=
  rationalCorner_iff_tate ℓ

example (x : LinearMap.ker (QuadricEtale.restrict ℓ)) :
    (twistedDiagonalEquiv ℓ x).val =
      (1 : Coefficients ℓ) ⊗ₜ[ℚ_[ℓ]] ((2 : ℚ_[ℓ])⁻¹ • (x.val + QuadricEtale.swap ℓ x.val)) +
      omega ℓ ⊗ₜ[ℚ_[ℓ]] ((2 : ℚ_[ℓ])⁻¹ • (x.val - QuadricEtale.swap ℓ x.val)) :=
  twistedDiagonalEquiv_apply ℓ x

example : (twistedGenerator ℓ).val = quadraticCycle ℓ := by
  rw [twistedGenerator_val, quadraticCycle, signedExtension_generator]

example : Function.Surjective (twistedObstruction ℓ) ∧
    LinearMap.ker (twistedObstruction ℓ) = Submodule.span ℚ_[ℓ] {twistedGenerator ℓ} :=
  ⟨twistedObstruction_surjective ℓ, ker_twistedObstruction ℓ⟩

example : moduloLine (K := ℚ_[ℓ]) (twistedGenerator ℓ) ≃ₗ[ℚ_[ℓ]]
    LinearMap.ker (rationalTatePull ℓ EtaleRuling.Δ) := twistedQuotientEquiv ℓ

example : RationalCorner ℓ ↔ ¬ SignedTowerWitness ℓ :=
  rationalCorner_iff_no_signedTower ℓ

example (h : ∀ z : Tate ℓ (EtaleCohomology.H bigUnits 2 plane),
    ∃ k : ℕ, ∀ n, addOrderOf (z.entry n) ≤ k) : RationalCorner ℓ :=
  rationalCorner_of_plane_bounds ℓ h

example : Subsingleton (SingularAb.planeH2 ℓ) := SingularAb.planeH2_subsingleton ℓ

example (cmp : smallH ℓ 2 plane 1 →+ SingularAb.planeH2 ℓ)
    (hi : Function.Injective cmp) (x : twistedDiagonal ℓ) :
    ∃! c : ℚ_[ℓ], c • twistedGenerator ℓ = x :=
  twisted_line_of_plane_comparison ℓ cmp hi x

end

open Lean Elab Command in
run_cmd do
  let env ← Lean.getEnv
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  for decl in [
      `HodgeConjecture.SingularAb.cohomology,
      `HodgeConjecture.SingularAb.contractible,
      `HodgeConjecture.SingularAb.planeH2,
      `HodgeConjecture.SingularAb.planeH2_subsingleton,
      `HodgeConjecture.EtaleRuling.plane_torsion_zero_of_comparison,
      `HodgeConjecture.EtaleRuling.rationalCorner_of_plane_comparison,
      `HodgeConjecture.EtaleRuling.twisted_line_of_plane_comparison,
      `HodgeConjecture.EtaleRuling.tensor_expansion,
      `HodgeConjecture.EtaleAdic.torsionAt,
      `HodgeConjecture.EtaleAdic.torsionStep,
      `HodgeConjecture.EtaleAdic.torsionTower,
      `HodgeConjecture.EtaleAdic.Tate,
      `HodgeConjecture.EtaleAdic.rationalTate,
      `HodgeConjecture.EtaleAdic.Tate.entry,
      `HodgeConjecture.EtaleAdic.Tate.entry_zero,
      `HodgeConjecture.EtaleAdic.Tate.step,
      `HodgeConjecture.EtaleAdic.Tate.shift,
      `HodgeConjecture.EtaleAdic.Tate.ext,
      `HodgeConjecture.EtaleAdic.Tate.ofSequence,
      `HodgeConjecture.EtaleAdic.Tate.mapAt,
      `HodgeConjecture.EtaleAdic.Tate.map,
      `HodgeConjecture.EtaleAdic.Tate.map_entry,
      `HodgeConjecture.EtaleAdic.Tate.one_tmul_eq_zero,
      `HodgeConjecture.EtaleTate.kummerObstruction_step,
      `HodgeConjecture.EtaleTate.lift_kummerObstruction,
      `HodgeConjecture.EtaleTate.obstructionAt,
      `HodgeConjecture.EtaleTate.integralObstruction,
      `HodgeConjecture.EtaleTate.integralObstruction_entry,
      `HodgeConjecture.EtaleTate.rationalObstruction,
      `HodgeConjecture.EtaleTate.rationalObstruction_tmul,
      `HodgeConjecture.EtaleTate.integralObstruction_surjective,
      `HodgeConjecture.EtaleTate.rationalObstruction_surjective,
      `HodgeConjecture.EtaleTate.integralTatePull,
      `HodgeConjecture.EtaleTate.rationalTatePull,
      `HodgeConjecture.EtaleTate.integralObstruction_natural,
      `HodgeConjecture.EtaleTate.rationalObstruction_natural,
      `HodgeConjecture.EtaleRuling.integralObstruction_zero_iff,
      `HodgeConjecture.EtaleRuling.rationalObstruction_zero_iff,
      `HodgeConjecture.EtaleRuling.rationalCorner_iff_tate,
      `HodgeConjecture.EtaleRuling.diagonalObstruction,
      `HodgeConjecture.EtaleRuling.diagonalObstruction_apply,
      `HodgeConjecture.EtaleRuling.diagonalObstruction_surjective,
      `HodgeConjecture.EtaleRuling.diagonalObstruction_zero_iff,
      `HodgeConjecture.EtaleRuling.twistedDiagonal,
      `HodgeConjecture.EtaleRuling.mem_twistedDiagonal,
      `HodgeConjecture.EtaleRuling.twistedDiagonalEquiv,
      `HodgeConjecture.EtaleRuling.twistedDiagonalEquiv_apply,
      `HodgeConjecture.EtaleRuling.twistedDiagonalEquiv_symm_apply,
      `HodgeConjecture.EtaleRuling.twistedDiagonalEquiv_normalized,
      `HodgeConjecture.EtaleRuling.twistedDiagonalEquiv_multiple,
      `HodgeConjecture.EtaleRuling.twistedGenerator,
      `HodgeConjecture.EtaleRuling.twistedGenerator_val,
      `HodgeConjecture.EtaleRuling.twistedObstruction,
      `HodgeConjecture.EtaleRuling.twistedObstruction_apply,
      `HodgeConjecture.EtaleRuling.twistedObstruction_surjective,
      `HodgeConjecture.EtaleRuling.ker_twistedObstruction,
      `HodgeConjecture.EtaleRuling.moduloLine,
      `HodgeConjecture.EtaleRuling.twistedQuotientEquiv,
      `HodgeConjecture.EtaleRuling.twistedQuotientEquiv_mk,
      `HodgeConjecture.EtaleRuling.rationalCorner_iff_tateKernel,
      `HodgeConjecture.EtaleRuling.unitsPull₂,
      `HodgeConjecture.EtaleRuling.rationalCorner_iff_integralTateKernel,
      `HodgeConjecture.EtaleRuling.SignedTowerWitness,
      `HodgeConjecture.EtaleRuling.rationalCorner_iff_no_signedTower,
      `HodgeConjecture.EtaleRuling.not_rationalCorner_iff_chart_orders,
      `HodgeConjecture.EtaleRuling.rationalCorner_of_plane_bounds,
      `HodgeConjecture.PadicQuadratic.no_square,
      `HodgeConjecture.PadicQuadratic.noRoot,
      `HodgeConjecture.PadicQuadratic.Coefficients,
      `HodgeConjecture.PadicQuadratic.finrank_eq_two,
      `HodgeConjecture.PadicQuadratic.omega,
      `HodgeConjecture.PadicQuadratic.omega_sq,
      `HodgeConjecture.PadicQuadratic.omega_ne_zero,
      `HodgeConjecture.PadicQuadratic.conjugation,
      `HodgeConjecture.PadicQuadratic.conjugation_omega,
      `HodgeConjecture.PadicQuadratic.conjugation_omega_ne,
      `HodgeConjecture.ProjectiveLineTransition.coeff,
      `HodgeConjecture.ProjectiveLineTransition.coeff_tmul,
      `HodgeConjecture.ProjectiveLineTransition.coeff_generator,
      `HodgeConjecture.ProjectiveLineTransition.schemeExtension,
      `HodgeConjecture.ProjectiveLineTransition.schemeExtension_tmul,
      `HodgeConjecture.ProjectiveLineTransition.etaleExtension,
      `HodgeConjecture.ProjectiveLineTransition.etaleExtension_apply,
      `HodgeConjecture.ProjectiveLineTransition.etaleExtension_tmul,
      `HodgeConjecture.ProjectiveLineTransition.etaleExtension_injective,
      `HodgeConjecture.ProjectiveLineTransition.etaleExtension_range,
      `HodgeConjecture.EtaleRuling.rational_signed_baseChange,
      `HodgeConjecture.EtaleRuling.kernel_baseChange_iff_rationalCorner,
      `HodgeConjecture.EtaleRuling.tmul_eq_zero_iff_of_ne_zero,
      `HodgeConjecture.EtaleRuling.fixed_signed_iff,
      `HodgeConjecture.EtaleRuling.chart_zero_baseChange,
      `HodgeConjecture.EtaleRuling.rationalCorner_iff_anti_test,
      `HodgeConjecture.EtaleRuling.omega_tmul_injective,
      `HodgeConjecture.EtaleRuling.anti_tensor_iff,
      `HodgeConjecture.EtaleRuling.anti_signed_iff,
      `HodgeConjecture.EtaleRuling.rationalCorner_iff_quadratic_test,
      `HodgeConjecture.EtaleRuling.rationalCorner_iff_anti_line,
      `HodgeConjecture.EtaleRuling.twisted_signed_iff,
      `HodgeConjecture.EtaleRuling.rationalCorner_iff_twisted_test,
      `HodgeConjecture.EtaleRuling.rationalCorner_iff_twisted_line,
      `HodgeConjecture.ProjectiveLineTransition.signedExtension,
      `HodgeConjecture.ProjectiveLineTransition.signedExtension_apply,
      `HodgeConjecture.ProjectiveLineTransition.signedExtension_generator,
      `HodgeConjecture.ProjectiveLineTransition.signedExtension_tmul,
      `HodgeConjecture.ProjectiveLineTransition.signedExtension_injective,
      `HodgeConjecture.ProjectiveLineTransition.signedExtension_range,
      `HodgeConjecture.ProjectiveLineTransition.signedExtension_iff,
      `HodgeConjecture.ProjectiveLineTransition.signedExtension_full_iff,
      `HodgeConjecture.ProjectiveLineTransition.quadraticCycle,
      `HodgeConjecture.ProjectiveLineTransition.quadraticCycle_ne_zero,
      `HodgeConjecture.ProjectiveLineTransition.quadraticCycle_signs,
      `HodgeConjecture.ProjectiveLineTransition.quadraticCycle_fixed_not_descended,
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
  let extensionChecks : List (Name × List Name) := [
    (`HodgeConjecture.EtaleRuling.twisted_line_of_plane_comparison,
      [`HodgeConjecture.EtaleRuling.rationalCorner_of_plane_comparison,
       `HodgeConjecture.EtaleRuling.rationalCorner_iff_twisted_line,
       `HodgeConjecture.EtaleRuling.not_rationalCorner_iff_chart_orders,
       `HodgeConjecture.EtaleTate.exists_kummerObstruction_iff,
       `HodgeConjecture.EtaleTate.stageEquiv,
       `HodgeConjecture.SingularAb.planeH2_subsingleton,
       `AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace,
       `TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor]),
    (`HodgeConjecture.EtaleTate.integralObstruction_surjective,
      [`HodgeConjecture.EtaleTate.lift_kummerObstruction,
       `HodgeConjecture.EtaleTate.kummerObstruction_step,
       `HodgeConjecture.EtaleTate.kummerStep,
       `HodgeConjecture.EtaleTate.exists_kummerObstruction_iff,
       `HodgeConjecture.EtaleTate.kummerObstruction_zero_iff,
       `HodgeConjecture.EtaleTate.kummer_step]),
    (`HodgeConjecture.EtaleRuling.rationalCorner_iff_tate,
      [`HodgeConjecture.EtaleRuling.rationalCorner_iff_all,
       `HodgeConjecture.EtaleRuling.rationalObstruction_zero_iff,
       `HodgeConjecture.EtaleRuling.detect_torsion,
       `HodgeConjecture.EtaleTate.integralObstruction_surjective,
       `HodgeConjecture.EtaleAdic.Tate.one_tmul_eq_zero]),
    (`HodgeConjecture.EtaleRuling.twistedQuotientEquiv,
      [`HodgeConjecture.EtaleRuling.twistedDiagonalEquiv,
       `HodgeConjecture.EtaleRuling.tensor_expansion,
       `HodgeConjecture.PadicQuadratic.conjugation_omega,
       `HodgeConjecture.EtaleRuling.ker_twistedObstruction,
       `HodgeConjecture.EtaleRuling.diagonalObstruction_zero_iff,
       `HodgeConjecture.EtaleRuling.rational_signed_iff,
       `HodgeConjecture.EtaleRuling.diagonalObstruction_surjective,
       `HodgeConjecture.EtaleTate.rationalObstruction_natural,
       `HodgeConjecture.EtaleTate.lift_kummerObstruction,
       `LinearMap.quotKerEquivOfSurjective]),
    (`HodgeConjecture.EtaleRuling.not_rationalCorner_iff_chart_orders,
      [`HodgeConjecture.EtaleRuling.rationalCorner_iff_no_signedTower,
       `HodgeConjecture.EtaleRuling.rationalCorner_iff_integralTateKernel,
       `HodgeConjecture.EtaleRuling.rationalCorner_iff_tateKernel,
       `HodgeConjecture.EtaleRuling.detect_prime_torsion,
       `HodgeConjecture.QuadricFixedDiagonal.diagonal_exchange,
       `HodgeConjecture.QuadricFixedDiagonal.exchange_comp,
       `HodgeConjecture.EtaleAdic.Tate.shift,
       `addOrderOf_eq_prime_pow]),
    (`HodgeConjecture.ProjectiveLineTransition.schemeExtension_tmul,
      [`HodgeConjecture.ProjectiveLineTransition.coeff_tmul,
       `HodgeConjecture.ProjectiveLineTransition.schemeChern_residue,
       `HodgeConjecture.ProjectiveLineDeRham.schemeResidueEquiv]),
    (`HodgeConjecture.ProjectiveLineTransition.signedExtension_tmul,
      [`HodgeConjecture.ProjectiveLineTransition.etaleExtension_apply,
       `HodgeConjecture.ProjectiveLineTransition.coeff_tmul,
       `HodgeConjecture.QuadricEtale.aVanishingCycle]),
    (`HodgeConjecture.ProjectiveLineTransition.etaleExtension_tmul,
      [`HodgeConjecture.ProjectiveLineTransition.etaleChern_powers,
       `HodgeConjecture.ProjectiveLineTransition.coeff_tmul]),
    (`HodgeConjecture.ProjectiveLineTransition.signedExtension_iff,
      [`HodgeConjecture.ProjectiveLineTransition.signedExtension_injective,
       `HodgeConjecture.EtaleRuling.rational_signed_baseChange,
       `HodgeConjecture.EtaleRuling.rational_signed_iff,
       `Module.Flat.ker_lTensor_eq,
       `Submodule.baseChange_span]),
    (`HodgeConjecture.ProjectiveLineTransition.signedExtension_full_iff,
      [`HodgeConjecture.EtaleRuling.kernel_baseChange_iff_rationalCorner,
       `HodgeConjecture.EtaleRuling.kernel_iff_rationalCorner,
       `Submodule.baseChange_inj,
       `Module.Flat.ker_lTensor_eq]),
    (`HodgeConjecture.EtaleRuling.fixed_signed_iff,
      [`HodgeConjecture.GaloisDescent.mem_range_tensorInclude_iff_fixed,
       `HodgeConjecture.EtaleRuling.rational_signed_iff]),
    (`HodgeConjecture.EtaleRuling.rationalCorner_iff_anti_line,
      [`HodgeConjecture.EtaleRuling.anti_signed_iff,
       `HodgeConjecture.EtaleRuling.anti_tensor_iff,
       `HodgeConjecture.EtaleRuling.rationalCorner_iff_quadratic_test,
       `HodgeConjecture.EtaleRuling.rationalCorner_iff_anti_test,
       `HodgeConjecture.PadicQuadratic.conjugation_omega,
       `HodgeConjecture.PadicQuadratic.omega_ne_zero,
       `HodgeConjecture.PadicQuadratic.no_square]),
    (`HodgeConjecture.EtaleRuling.rationalCorner_iff_twisted_line,
      [`HodgeConjecture.EtaleRuling.twisted_signed_iff,
       `HodgeConjecture.EtaleRuling.rational_signed_baseChange,
       `HodgeConjecture.EtaleRuling.anti_signed_iff,
       `HodgeConjecture.EtaleRuling.rationalCorner_iff_twisted_test,
       `HodgeConjecture.QuadricEtale.involutive,
       `HodgeConjecture.QuadricEtale.restrict_swap,
       `HodgeConjecture.PadicQuadratic.conjugation_omega]),
    (`HodgeConjecture.ProjectiveLineTransition.quadraticCycle_fixed_not_descended,
      [`HodgeConjecture.ProjectiveLineTransition.quadraticCycle_signs,
       `HodgeConjecture.ProjectiveLineTransition.quadraticCycle_ne_zero,
       `HodgeConjecture.PadicQuadratic.conjugation_omega,
       `HodgeConjecture.QuadricEtale.normalizedCycle_properties,
       `HodgeConjecture.GaloisDescent.mem_range_tensorInclude_iff_fixed])]
  for (endpoint, required) in checks ++ extensionChecks do
    let deps := HodgeConjecture.Research.declarationDependencies env endpoint
    for d in required do
      unless deps.contains d do throwError "Missing dependency {d} for {endpoint}"
    -- The extended chart and Tate results can use the prime-level chart counts.
    let excluded := [`HodgeConjecture.EtaleLine.LineBound,
        `HodgeConjecture.QuadricEtale.QuadricBound,
        `HodgeConjecture.QuadricEtale.PrimeQuadricBound,
        `HodgeConjecture.QuadricEtale.SmallQuadricBound]
    let chartCounts := [`HodgeConjecture.EtaleRuling.kummerChart,
        `HodgeConjecture.EtaleRuling.lineKernel_card]
    let original := checks.any (fun c => c.1 == endpoint)
    for d in (if original then excluded ++ chartCounts else excluded) do
      unless (env.find? d).isSome do throwError "Unknown declaration {d}"
      if deps.contains d then throwError "Unexpected counting assumption {d} for {endpoint}"
    logInfo m!"Verified proof dependencies for {endpoint}"
