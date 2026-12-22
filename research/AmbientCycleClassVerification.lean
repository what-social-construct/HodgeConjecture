module

public import HodgeConjecture.Realization.WindingResidues
public import HodgeConjecture.Realization.SupportedSpan
public import HodgeConjecture.Realization.TopDimensionalCycleClass
public import HodgeConjecture.Realization.DeRham.ProjectiveLineResidues
public import HodgeConjecture.Realization.DeRham.ProjectiveLineClopenNaturality
import Lean.Util.CollectAxioms

/-! Checks for ambient realization, geometric support, and principal descent.
Run `make check-ambient-cycle-class` from the repository root. -/

open AlgebraicGeometry CategoryTheory HodgeConjecture
open SchemeCycles OpenCycleClass AmbientCycleClass

noncomputable section

-- No lower-vanishing input is required for structural zero-cycles.
example {Y : Scheme.{0}} (p : Y ⟶ Spec (.of ℂ)) [LocallyOfFiniteType p] (m : ℕ) :
    LowerVanishing p (DimensionFunction.ofLocallyOfFiniteType ℂ Y p) 0 m :=
  lowerVanishing_of_bound p _ 0 (DimensionFunction.ofLocallyOfFiniteType_nonneg ℂ Y p) m

-- Descent gives a unique compatible map simultaneously on every open.
example {Y : Scheme.{0}} [IsNoetherian Y] (p : Y ⟶ Spec (.of ℂ))
    (δ : DimensionFunction Y) (n : ℤ) (k : ℕ) (τ : Representatives p δ n (k + 1))
    (h : HasResidues p δ n k τ) {U : Scheme.{0}} (i : U ⟶ Y) [IsOpenImmersion i] :
    letI := openImmersion_isNoetherian i
    ∃! a : RationalChowGroup (δ.comapOpenImmersion i) n →ₗ[ℚ]
        SchemeBetti.Cohomology (i ≫ p) (k + 1),
      ∀ z, a (rationalChowOpenRestriction δ i n z) =
        SchemeBetti.pullback (y := p) i rfl (k + 1) (ofResidues p δ n k τ h z) :=
  (respectsSupports_iff p δ n (k + 1) _).mp (ofResidues_respectsSupports p δ n k τ h) i

-- On the punctured complex plane the reciprocal has negative orientation.
open PuncturedComplexCircle SingularSupports in
example (f : TopCat.of Plane ⟶ TopCat.of Plane) (hf : ∀ x, (f x).val = x.val⁻¹) :
    residue ℂ {0} 1 (windingClass f) = -ComplexPointThom.thomClass := by
  let u : TopCat.of ↥(Set.univ : Set ℂ) ⟶ TopCat.of Plane :=
    TopCat.ofHom (ContinuousMap.const _ ⟨1, one_ne_zero⟩)
  have h := residue_coordinate f (-1) Set.univ isOpen_univ (Set.mem_univ _) u (by
    intro x
    rw [hf]
    change x.val⁻¹ = 1 * x.val ^ (-1 : ℤ)
    simp)
  simpa using h

end

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  let declarations := [
    `HodgeConjecture.SingularSupports.puncturedBoundary_pullback,
    `HodgeConjecture.SingularSupports.windingBoundary_pullback,
    `HodgeConjecture.SingularSupports.puncturedInclusion,
    `HodgeConjecture.SingularSupports.puncturedBoundary_shrink,
    `HodgeConjecture.SingularSupports.windingBoundary_shrink,
    `HodgeConjecture.SingularSupports.windingBoundary_eq_of_unit_mul_zpow,
    `HodgeConjecture.SingularSupports.windingBoundary_eq_of_unit,
    `HodgeConjecture.AmbientCycleClass.closedImage_support_subset,
    `HodgeConjecture.AmbientCycleClass.closedOrientation,
    `HodgeConjecture.AmbientCycleClass.closed_cycle_formula,
    `HodgeConjecture.AmbientCycleClass.representable_iff_span,
    `HodgeConjecture.AmbientCycleClass.exists_closed_lift_iff,
    `HodgeConjecture.AmbientCycleClass.vanishing_criterion_iff_span,
    `HodgeConjecture.SingularSupports.residue,
    `HodgeConjecture.SingularSupports.exists_residue_iff,
    `HodgeConjecture.SingularSupports.triple_zero,
    `HodgeConjecture.SingularSupports.triple,
    `HodgeConjecture.SingularSupports.triple_shortExact,
    `HodgeConjecture.SingularSupports.remaining,
    `HodgeConjecture.SingularSupports.remove,
    `HodgeConjecture.SingularSupports.range_extension_eq_ker_remove,
    `HodgeConjecture.SingularSupports.remove_injective,
    `HodgeConjecture.SingularSupports.remove_surjective,
    `HodgeConjecture.SingularSupports.removalEquiv,
    `HodgeConjecture.SingularSupports.coprod_extension_bijective,
    `HodgeConjecture.SingularSupports.eq_of_remove_eq,
    `HodgeConjecture.SingularSupports.remaining_union,
    `HodgeConjecture.SingularSupports.separate,
    `HodgeConjecture.SingularSupports.piece,
    `HodgeConjecture.SingularSupports.piece_extension_ne,
    `HodgeConjecture.SingularSupports.eq_of_piece_eq,
    `HodgeConjecture.SingularSupports.pieceSpace,
    `HodgeConjecture.SingularSupports.pieceSupport,
    `HodgeConjecture.SingularSupports.isClosed_pieceSupport,
    `HodgeConjecture.SingularSupports.pieceComplementMap,
    `HodgeConjecture.SingularSupports.piece_residue,
    `HodgeConjecture.SingularSupports.puncturedCover,
    `HodgeConjecture.SingularSupports.puncturedBoundary,
    `HodgeConjecture.SingularSupports.forget_puncturedBoundary,
    `HodgeConjecture.SingularSupports.forget_puncturedBoundary_eq_zero_iff,
    `HodgeConjecture.SingularSupports.puncturedBoundary_of_neighborhood_extension,
    `HodgeConjecture.SingularSupports.puncturedBoundary_of_extension,
    `HodgeConjecture.SingularSupports.forget_puncturedBoundary_of_extension,
    `HodgeConjecture.SingularSupports.exists_puncturedBoundary_iff,
    `HodgeConjecture.SingularSupports.windingClass,
    `HodgeConjecture.SingularSupports.windingBoundary,
    `HodgeConjecture.SingularSupports.windingBoundary_eq_pullback,
    `HodgeConjecture.SingularSupports.forget_windingBoundary_of_extension,
    `HodgeConjecture.SingularSupports.windingBoundary_at_zero,
    `HodgeConjecture.SingularSupports.windingClass_mul,
    `HodgeConjecture.SingularSupports.windingClass_zpow,
    `HodgeConjecture.SingularSupports.windingClass_mul_zpow,
    `HodgeConjecture.AmbientCycleClass.isClosed_complexSupport,
    `HodgeConjecture.AmbientCycleClass.coefficients,
    `HodgeConjecture.AmbientCycleClass.coefficients_apply,
    `HodgeConjecture.AmbientCycleClass.onCycles,
    `HodgeConjecture.AmbientCycleClass.onCycles_fundamentalCycle,
    `HodgeConjecture.AmbientCycleClass.KillsPrincipal,
    `HodgeConjecture.AmbientCycleClass.ofGenerators,
    `HodgeConjecture.AmbientCycleClass.ofGenerators_apply,
    `HodgeConjecture.AmbientCycleClass.ofGenerators_fundamentalClass,
    `HodgeConjecture.AmbientCycleClass.onCycles_eq_comp,
    `HodgeConjecture.AmbientCycleClass.killsPrincipal_iff,
    `HodgeConjecture.AmbientCycleClass.ofGenerators_respectsSupports,
    `HodgeConjecture.AmbientCycleClass.cycleSupport,
    `HodgeConjecture.AmbientCycleClass.isClosed_cycleSupport,
    `HodgeConjecture.AmbientCycleClass.Representatives,
    `HodgeConjecture.AmbientCycleClass.absolute,
    `HodgeConjecture.AmbientCycleClass.weightedClass,
    `HodgeConjecture.AmbientCycleClass.forget_weightedClass,
    `HodgeConjecture.AmbientCycleClass.divisor,
    `HodgeConjecture.AmbientCycleClass.HasResidues,
    `HodgeConjecture.AmbientCycleClass.hasResidues_iff_killsPrincipal,
    `HodgeConjecture.AmbientCycleClass.hasResidues_iff,
    `HodgeConjecture.AmbientCycleClass.ofResidues,
    `HodgeConjecture.AmbientCycleClass.ofResidues_fundamentalClass,
    `HodgeConjecture.AmbientCycleClass.ofResidues_respectsSupports,
    `HodgeConjecture.AmbientCycleClass.ofResidues_apply,
    `HodgeConjecture.AmbientCycleClass.supported_iff_ofResidues,
    `HodgeConjecture.AmbientCycleClass.intersections,
    `HodgeConjecture.AmbientCycleClass.isClosed_intersections,
    `HodgeConjecture.AmbientCycleClass.intersections_lt,
    `HodgeConjecture.AmbientCycleClass.pointsOver,
    `HodgeConjecture.AmbientCycleClass.pointsOver_intersections_subset,
    `HodgeConjecture.AmbientCycleClass.disjoint_off_intersections,
    `HodgeConjecture.AmbientCycleClass.LowerVanishing,
    `HodgeConjecture.AmbientCycleClass.lowerVanishing_of_bound,
    `HodgeConjecture.AmbientCycleClass.pointsOver_subset,
    `HodgeConjecture.AmbientCycleClass.extend,
    `HodgeConjecture.AmbientCycleClass.extend_eq_iff,
    `HodgeConjecture.AmbientCycleClass.fromPunctured,
    `HodgeConjecture.AmbientCycleClass.Term,
    `HodgeConjecture.AmbientCycleClass.carrier,
    `HodgeConjecture.AmbientCycleClass.crossings,
    `HodgeConjecture.AmbientCycleClass.crossings_lt,
    `HodgeConjecture.AmbientCycleClass.MatchesComponents,
    `HodgeConjecture.AmbientCycleClass.weightedClass_matches,
    `HodgeConjecture.AmbientCycleClass.matchesComponents_iff,
    `HodgeConjecture.AmbientCycleClass.HasComponentResidues,
    `HodgeConjecture.AmbientCycleClass.hasComponentResidues_iff,
    `HodgeConjecture.AmbientCycleClass.ofComponentResidues,
    `HodgeConjecture.AmbientCycleClass.ofComponentResidues_respectsSupports,
    `HodgeConjecture.AmbientCycleClass.ofComponentResidues_restrict,
    `HodgeConjecture.SingularSupports.windingClass_comp,
    `HodgeConjecture.SingularSupports.HasLocalPower,
    `HodgeConjecture.SingularSupports.residue_of_localPower,
    `HodgeConjecture.SingularSupports.residue_coordinate,
    `HodgeConjecture.AmbientCycleClass.HasLocalEquations,
    `HodgeConjecture.AmbientCycleClass.componentResidues_of_localEquations,
    `HodgeConjecture.AmbientCycleClass.ofLocalEquations,
    `HodgeConjecture.AmbientCycleClass.ofLocalEquations_fundamentalClass,
    `HodgeConjecture.AmbientCycleClass.ofLocalEquations_respectsSupports,
    `HodgeConjecture.TopDimensionalCycleClass.PathStable,
    `HodgeConjecture.TopDimensionalCycleClass.pathStable_of_open,
    `HodgeConjecture.TopDimensionalCycleClass.indicatorCocycle,
    `HodgeConjecture.TopDimensionalCycleClass.Normalized,
    `HodgeConjecture.TopDimensionalCycleClass.Normalized.unique,
    `HodgeConjecture.TopDimensionalCycleClass.Normalized.pathStable,
    `HodgeConjecture.TopDimensionalCycleClass.Normalized.respectsSupports,
    `HodgeConjecture.TopDimensionalCycleClass.Normalized.restrict,
    `HodgeConjecture.TopDimensionalCycleClass.Normalized.natural,
    `HodgeConjecture.TopDimensionalCycleClass.isEmpty_principalRelationData,
    `HodgeConjecture.TopDimensionalCycleClass.cycleClass,
    `HodgeConjecture.TopDimensionalCycleClass.normalized,
    `HodgeConjecture.TopDimensionalCycleClass.respectsSupports,
    `HodgeConjecture.TopDimensionalCycleClass.exists_normalized_iff,
    `HodgeConjecture.TopDimensionalCycleClass.generic_bound,
    `HodgeConjecture.TopDimensionalCycleClass.pathStable_generic,
    `HodgeConjecture.TopDimensionalCycleClass.genericCycleClass,
    `HodgeConjecture.TopDimensionalCycleClass.genericCycleClass_respectsSupports,
    `HodgeConjecture.TopDimensionalCycleClass.genericCycleClass_fundamentalClass,
    `HodgeConjecture.TopDimensionalCycleClass.genericCycleClass_injective,
    `HodgeConjecture.TopDimensionalCycleClass.genericCycleClass_bijective,
    `HodgeConjecture.ClopenBetti.exists_forget_of_clopen,
    `HodgeConjecture.ClopenBetti.exists_forget_restrict_fundamentalClass,
    `HodgeConjecture.ClopenBetti.cycleClass_respectsSupports,
    `HodgeConjecture.ClopenBetti.cycleClass_respectsSupports_iff,
    `HodgeConjecture.OpenCycleClass.complexSupport_eq_singleton_of_degree_zero,
    `HodgeConjecture.ProjectiveLineProductBetti.supportPoint,
    `HodgeConjecture.ProjectiveLineProductBetti.preimage_supportPoint,
    `HodgeConjecture.ProjectiveLineProductBetti.pointThom,
    `HodgeConjecture.ProjectiveLineProductBetti.forget_pointThom,
    `HodgeConjecture.ProjectiveLineProductBetti.pointThom_unique,
    `HodgeConjecture.ProjectiveLineProductBetti.canonicalCycleClass_respectsSupports,
    `HodgeConjecture.ProjectiveLineProductBetti.absolute_pointThom,
    `HodgeConjecture.ProjectiveLineProductBetti.onCycles_pointThom,
    `HodgeConjecture.ProjectiveLineProductBetti.pointThom_residue_iff,
    `HodgeConjecture.ProjectiveLineProductBetti.pointThom_hasResidues,
    `HodgeConjecture.ProjectiveLineProductBetti.ofResidues_eq_canonicalCycleClass,
    `HodgeConjecture.ProjectiveLineDoubleCoverCoverage.upstairsCycleClass_respectsSupports]
  for declaration in declarations do
    unless (env.find? declaration).isSome do
      throwError "Missing declaration {declaration}"
    let axioms ← Lean.collectAxioms declaration
    let actual := axioms.toList
    for axiomName in actual do
      unless permitted.contains axiomName do
        throwError "Unexpected axiom {axiomName} in {declaration}"
    logInfo m!"PASS standard-three axiom allowlist: {declaration}; actual {actual}"
