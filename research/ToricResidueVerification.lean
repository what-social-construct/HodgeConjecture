module

public import HodgeConjecture.Geometry.DiagonalSingularity
public import HodgeConjecture.Geometry.DiagonalRefinement
public import HodgeConjecture.LinearAlgebra.InvolutionSplitting
public import HodgeConjecture.Realization.ToricClosedSupport
public import HodgeConjecture.Realization.ToricSupportProjector
public import HodgeConjecture.Realization.Chow.Examples.ToricSupportTests
public import HodgeConjecture.Realization.Betti.ProjectiveLineProjectedResidue
public import HodgeConjecture.Realization.Betti.ReducedSupportEquiv
public import HodgeConjecture.Realization.ToricChowRepresentatives
public import HodgeConjecture.Realization.Betti.ProjectiveLineResidueRepresentatives
public import HodgeConjecture.Realization.Betti.ProductFiberResidueRepresentatives
public import HodgeConjecture.Realization.ToricCurveSign
public import HodgeConjecture.Realization.Chow.Examples.SheetSymmetryTest
public import HodgeConjecture.Realization.ToricSheetTarget
public import HodgeConjecture.Realization.Chow.Examples.SplitDeckSupport
public import Lean.Util.CollectAxioms

/-!
# Toric smoothness, support and projected residue checks

The four-label obstruction concerns the original projective scheme.
The two-label example is an abstract comparison on split Chow classes.
The projective line and product tests use ordinary rational Chow groups.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry HodgeConjecture DiagonalToric DiagonalWeights ProjectiveToric

section

example : ¬ Smooth (structureMap (weight (I := Fin 4)) ℂ) :=
  not_smooth_of_four_embedding (Function.Embedding.refl _)

example : SplitResidualObstruction.Covers ℚ (SplitChowDiagonal.diagonalLinear ℚ (Fin 2))
    LinearMap.id ⊤ :=
  ToricSupportTests.diagonal_covers ℚ _

example : ¬ ToricResidualExclusion.MeetsTranspose ℚ
    (SplitChowDiagonal.diagonalLinear ℚ (Fin 2)) LinearMap.id
    (ToricSupportTests.vertexSupport ℚ _ _ (by decide : (0 : Fin 2) ≠ 1)) :=
  ToricSupportTests.vertex_fails_intersection ℚ (by decide : (0 : Fin 2) ≠ 1)

open ProjectiveLineComplexPoints in
example : ∃ b, ProjectiveLineProjectedResidue.projection (finite_ne_infinity 0) b ≠ 0 := by
  obtain ⟨b,hb⟩ := ProjectiveLineProjectedResidue.projection_surjective
    (finite_ne_infinity 0) ProjectiveLineBettiCohomology.coverGenerator
  exact ⟨b, by rw [hb]; exact ProjectiveLineBettiCohomology.coverGenerator_ne_zero⟩

example : Function.Bijective ProjectiveLineBettiCycleClass.cycleClass :=
  ⟨ProjectiveLineProjectedResidue.cycleClass_injective,
    ProjectiveLineBettiCycleClass.cycleClass_surjective⟩

open ProjectiveLineComplexPoints ProjectiveLineProjectedResidue in
example (u : LinearMap.range (projection (finite_ne_infinity 0))) :
    ∃! z, ProjectiveLineBettiCycleClass.cycleClass z = u.val := by
  obtain ⟨b,hb⟩ := u.property
  rw [← hb]
  exact projection_unique_chow (finite_ne_infinity 0) b

open ToricSupportedComparison SingularCochains in
example (u : Betti (Fin 2) 2)
    (hu : cohomologyPullback (swap (Fin 2)) 2 u = -u) :
    cohomologyPullback (DiagonalTestCurve.analytic (by decide : (0 : Fin 2) ≠ 1)) 2 u = 0 :=
  DiagonalTestCurve.pullback_negative _ hu

/- The permutation-invariant total degree cannot transport the constant
vertex assignment under all relabelings, even on two sheets. -/
open SplitChowCorrespondence ToricResidualExclusion in
example :
    let cl := (0 : EndAlgebra ℚ (Fin 2) →ₗ[ℚ] ℚ)
    let L := SheetSymmetryTest.total ℚ (Fin 2)
    let S := ToricSupportTests.vertexSupport ℚ cl L (by decide : (0 : Fin 2) ≠ 1)
    ¬ RelabelsQuadratics ℚ cl L S (MonoidHom.id (Equiv.Perm (Fin 2))) := by
  intro cl L S hr
  let ρ := MonoidHom.id (Equiv.Perm (Fin 2))
  have ht (a b : Fin 2) : ∃ g, ρ g a = b := ⟨Equiv.swap a b, Equiv.swap_apply_left a b⟩
  have hd := quadraticsDescend_of_two ℚ cl L ρ (by decide)
  have hz := (quadraticsDescend_iff ℚ cl L S ρ ht hr).mp hd
  exact SheetSymmetryTest.quadratic_survives ℚ (by decide : (0 : Fin 2) ≠ 1) (hz 0 1 (by decide))

/- The very same comparison and probe have genuine deck transport
on the split regular cover and no joint transport on a connected source. -/
open SplitChowCorrespondence SplitResidualProbes SplitResidualObstruction
  ToricResidualExclusion in
example :
    let π := MonoidHom.id (Equiv.Perm (Fin 2))
    let cl := (0 : EndAlgebra ℚ (Fin 2) →ₗ[ℚ] ℚ)
    let L := SheetSymmetryTest.total ℚ (Fin 2)
    let d := SplitGaloisSheets.regularAction (Equiv.Perm (Fin 2))
    let S := SplitDeckSupport.support π (by decide : (0 : Fin 2) ≠ 1) ℚ cl L
    DeckTransports ℚ cl L S π d (quadratic ℚ) ∧
      DeckTransports ℚ cl L S π d (cubic ℚ) ∧ ¬ Vanishes ℚ cl L := by
  intro π cl L d S
  have h : (0 : Fin 2) ≠ 1 := by decide
  exact ⟨fun g _ _ _ _ _ ↦ SplitDeckSupport.orbit_deck π h g,
    fun g _ _ _ _ _ ↦ SplitDeckSupport.orbit_deck π h g,
    SheetSymmetryTest.not_vanishes ℚ h⟩

open SplitChowCorrespondence SplitResidualProbes ToricResidualExclusion in
example {Y : Scheme.{0}} [ConnectedSpace Y] :
    let π := MonoidHom.id (Equiv.Perm (Fin 2))
    let cl := (0 : EndAlgebra ℚ (Fin 2) →ₗ[ℚ] ℚ)
    let L := SheetSymmetryTest.total ℚ (Fin 2)
    ∀ S : ToricResidualExclusion.Support ℚ cl L Y,
      ¬ (RelabelsQuadratics ℚ cl L S π ∧ RelabelsProbe ℚ cl L S π (cubic ℚ)) := by
  intro π cl L S h
  exact SheetSymmetryTest.not_vanishes ℚ (by decide : (0 : Fin 2) ≠ 1)
    ((full_transport_iff_vanishes ℚ cl L S).mp h)

/- The two mixed components from the Galois comparison vanish on the
image of the reduced forgetful map. -/
open SingularSupports in
example (X : Type) [TopologicalSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B) (k : ℕ) :
    let J := LinearMap.range (projectedResidue X hA hB hd k)
    let e := leftProjector X hA hB hd (k + 1)
    let r := (J.mkQ.comp (forget X (A ∪ B) (k + 1))).rangeRestrict
    ∃ p : Module.End ℚ (LinearMap.range (J.mkQ.comp (forget X (A ∪ B) (k + 1)))),
      IsIdempotentElem p ∧ (∀ x, (1 - p) (r (e x)) = 0) ∧ (∀ x, p (r ((1 - e) x)) = 0) := by
  intro J e r
  obtain ⟨p, ⟨hp, h⟩, -⟩ := projectedResidue_square X hA hB hd k
  exact ⟨p, hp, (InvolutionSplitting.comparison_iff
    (leftProjector_idempotent X hA hB hd (k + 1)) hp r).mp
      (fun x ↦ (LinearMap.congr_fun h x).symm)⟩

end

open Lean Elab Command in
run_cmd do
  let env ← Lean.getEnv
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  let declarations := [
      `HodgeConjecture.DiagonalToric.transpose_over,
      `HodgeConjecture.DiagonalToric.rationalProjection,
      `HodgeConjecture.DiagonalToric.complex_isPullback,
      `HodgeConjecture.DiagonalToric.transpose_rationalProjection,
      `HodgeConjecture.DiagonalToric.Point,
      `HodgeConjecture.DiagonalToric.pointTranspose,
      `HodgeConjecture.DiagonalToric.continuous_pointTranspose,
      `HodgeConjecture.DiagonalToric.pointTranspose_twice,
      `HodgeConjecture.DiagonalToric.rationalPointImage,
      `HodgeConjecture.DiagonalToric.continuous_rationalPointImage,
      `HodgeConjecture.DiagonalToric.rationalPointImage_transpose,
      `HodgeConjecture.DiagonalToric.mapsTo_closed_image,
      `HodgeConjecture.DiagonalToric.disjoint_on_refinement,
      `HodgeConjecture.DiagonalToric.disjoint_on_fixed_refinement,
      `HodgeConjecture.DiagonalToric.not_smooth_of_four_labels,
      `HodgeConjecture.DiagonalToric.not_smooth_of_four_embedding,
      `HodgeConjecture.MonomialChart.specToProj_fixed_of_scaled,
      `HodgeConjecture.DiagonalToric.vertexHeight,
      `HodgeConjecture.DiagonalToric.vertexHeight_face,
      `HodgeConjecture.DiagonalToric.vertexMonoid,
      `HodgeConjecture.DiagonalToric.vertexEval,
      `HodgeConjecture.DiagonalToric.vertexEval_single,
      `HodgeConjecture.DiagonalToric.vertexEval_entry,
      `HodgeConjecture.DiagonalToric.vertex,
      `HodgeConjecture.DiagonalToric.vertex_character_fixed,
      `HodgeConjecture.DiagonalToric.vertex_act,
      `HodgeConjecture.DiagonalToric.tangentOffset,
      `HodgeConjecture.DiagonalToric.tangentOffset_generator,
      `HodgeConjecture.DiagonalToric.tangentOffset_of_height_zero,
      `HodgeConjecture.DiagonalToric.tangentFactor,
      `HodgeConjecture.DiagonalToric.vertexTangentMonoid,
      `HodgeConjecture.DiagonalToric.vertexTangent,
      `HodgeConjecture.DiagonalToric.vertexTangent_single,
      `HodgeConjecture.DiagonalToric.vertexTangent_zero,
      `HodgeConjecture.DiagonalToric.vertexTangent_entry,
      `HodgeConjecture.DiagonalToric.vertexTangent_left,
      `HodgeConjecture.DiagonalToric.vertexTangent_right,
      `HodgeConjecture.DiagonalToric.vertexTangent_left_other,
      `HodgeConjecture.DiagonalToric.vertexTangent_right_other,
      `HodgeConjecture.MonomialChart.lift_evaluation_of_smooth,
      `HodgeConjecture.SquareZeroLift.B,
      `HodgeConjecture.SquareZeroLift.commRing,
      `HodgeConjecture.SquareZeroLift.algebra,
      `HodgeConjecture.SquareZeroLift.scalar,
      `HodgeConjecture.SquareZeroLift.e,
      `HodgeConjecture.SquareZeroLift.f,
      `HodgeConjecture.SquareZeroLift.J,
      `HodgeConjecture.SquareZeroLift.C,
      `HodgeConjecture.SquareZeroLift.r,
      `HodgeConjecture.SquareZeroLift.square_zero,
      `HodgeConjecture.SquareZeroLift.r_mul_r,
      `HodgeConjecture.SquareZeroLift.no_lift,
      `HodgeConjecture.SingularSupports.disjointSupportEquiv,
      `HodgeConjecture.SingularSupports.forget_disjointSupportEquiv,
      `HodgeConjecture.SingularSupports.residueOnLeft,
      `HodgeConjecture.SingularSupports.projectedResidue,
      `HodgeConjecture.SingularSupports.inf_range_forget_eq_range_projectedResidue,
      `HodgeConjecture.SingularSupports.common_mem_range_of_projectedResidue,
      `HodgeConjecture.SingularSupports.common_eq_zero_of_complement_vanishing,
      `HodgeConjecture.ProjectiveLineProjectedResidue.singleton_carries_generator,
      `HodgeConjecture.ProjectiveLineProjectedResidue.projection,
      `HodgeConjecture.ProjectiveLineProjectedResidue.projection_surjective,
      `HodgeConjecture.ProjectiveLineProjectedResidue.projection_algebraic,
      `HodgeConjecture.ProjectiveLineProjectedResidue.no_absolute_square,
      `HodgeConjecture.ProjectiveLineProjectedResidue.readsLeft_mod_cycles,
      `HodgeConjecture.ToricSupportTests.vertexSupport,
      `HodgeConjecture.ToricSupportTests.diagonal_covers,
      `HodgeConjecture.ToricSupportTests.edge_survives,
      `HodgeConjecture.ToricSupportTests.vertex_fails_intersection,
      `HodgeConjecture.ToricSupportedComparison.over,
      `HodgeConjecture.ToricSupportedComparison.isClosed_over,
      `HodgeConjecture.ToricSupportedComparison.swap,
      `HodgeConjecture.ToricSupportedComparison.swap_twice,
      `HodgeConjecture.ToricSupportedComparison.swap_preimage,
      `HodgeConjecture.ToricSupportedComparison.Betti,
      `HodgeConjecture.ToricSupportedComparison.swap_supported,
      `HodgeConjecture.ToricSupportedComparison.Comparison,
      `HodgeConjecture.ToricSupportedComparison.carrier,
      `HodgeConjecture.ToricSupportedComparison.opposite,
      `HodgeConjecture.ToricSupportedComparison.carrier_closed,
      `HodgeConjecture.ToricSupportedComparison.opposite_closed,
      `HodgeConjecture.ToricSupportedComparison.separated_is_projectedResidue,
      `HodgeConjecture.ToricSupportedComparison.AlgebraicResidues,
      `HodgeConjecture.ToricSupportedComparison.nonalgebraic_residue_of_separation,
      `HodgeConjecture.ToricSupportedComparison.meetsTranspose_of_algebraicResidues,
      `HodgeConjecture.ToricSupportedComparison.algebraicResidues_of_complement_vanishing,
      `HodgeConjecture.ToricSupportedComparison.le_range_of_algebraicResidues,
      `HodgeConjecture.ToricSupportedComparison.toricBase,
      `HodgeConjecture.ToricSupportedComparison.supportIdeal,
      `HodgeConjecture.ToricSupportedComparison.over_eq_pointsOver,
      `HodgeConjecture.ToricSupportedComparison.toric_noetherian,
      `HodgeConjecture.ToricSupportedComparison.SpansProjectedResidues,
      `HodgeConjecture.ToricSupportedComparison.transfersResidues_of_span,
      `HodgeConjecture.ToricSupportedComparison.TransfersResidues,
      `HodgeConjecture.ToricSupportedComparison.algebraicResidues_of_transfer,
      `HodgeConjecture.GeometricHodge.counterexample_forces_toric_residue,
      `HodgeConjecture.GeometricHodge.at_of_toric_residues,
      `HodgeConjecture.GeometricHodge.at_of_toric_transfer,
      `HodgeConjecture.ProjectorDescent.ambiguity,
      `HodgeConjecture.ProjectorDescent.le_ker_iff,
      `HodgeConjecture.ProjectorDescent.le_ker_of_square,
      `HodgeConjecture.ProjectorDescent.reduced,
      `HodgeConjecture.ProjectorDescent.reduced_square,
      `HodgeConjecture.SingularSupports.leftProjector,
      `HodgeConjecture.SingularSupports.leftProjector_apply,
      `HodgeConjecture.SingularSupports.leftProjector_idempotent,
      `HodgeConjecture.SingularSupports.forget_projector_residue,
      `HodgeConjecture.SingularSupports.ambiguity_eq_range_projectedResidue,
      `HodgeConjecture.SingularSupports.projectedResidue_square,
      `HodgeConjecture.SingularSupports.projectedResidue_le_ker_of_square,
      `HodgeConjecture.SingularSupports.projectedResidue_le_ker_iff,
      `HodgeConjecture.SingularSupports.ReadsLeft,
      `HodgeConjecture.SingularSupports.readsLeft_iff,
      `HodgeConjecture.ToricSupportedComparison.TransfersSigns,
      `HodgeConjecture.ToricSupportedComparison.readsLeft_iff_transfersSigns,
      `HodgeConjecture.ToricSupportedComparison.TransfersOpposites,
      `HodgeConjecture.ToricSupportedComparison.transfersOpposites_of_transfer,
      `HodgeConjecture.ToricSupportedComparison.signed_vanishes,
      `HodgeConjecture.ToricSupportedComparison.vanishes_of_opposites,
      `HodgeConjecture.GeometricHodge.at_of_toric_opposites,
      `HodgeConjecture.SingularSupports.range_forget_union,
      `HodgeConjecture.SingularSupports.supportImageQuotientEquiv,
      `HodgeConjecture.SingularSupports.reducedImages_disjoint,
      `HodgeConjecture.SingularSupports.reducedSupportEquiv,
      `HodgeConjecture.SingularSupports.supportQuotientEquiv,
      `HodgeConjecture.SingularSupports.reducedSupportEquiv_apply,
      `HodgeConjecture.SingularSupports.reducedSupportEquiv_symm_apply,
      `HodgeConjecture.SingularSupports.reducedSupportEquiv_projector,
      `HodgeConjecture.ToricSupportedComparison.supportedPlus,
      `HodgeConjecture.ToricSupportedComparison.supportedMinus,
      `HodgeConjecture.ToricSupportedComparison.projectedResidue_signedParts,
      `HodgeConjecture.ToricSupportedComparison.sum_mem_projectedResidue,
      `HodgeConjecture.ToricSupportedComparison.projectedResidueSignEquiv,
      `HodgeConjecture.ToricSupportedComparison.projectedResidueSignEquiv_fst,
      `HodgeConjecture.ToricSupportedComparison.projectedResidueSignEquiv_snd,
      `HodgeConjecture.ToricSupportedComparison.projectedResidueSignEquiv_symm_apply,
      `HodgeConjecture.IrreducibleChow.generated,
      `HodgeConjecture.IrreducibleChow.injective_of_detected,
      `HodgeConjecture.IrreducibleChow.range_eq,
      `HodgeConjecture.IrreducibleChow.equivOfCoverage,
      `HodgeConjecture.IrreducibleChow.equivOfCoverage_apply,
      `HodgeConjecture.IrreducibleChow.unique_representative,
      `HodgeConjecture.IrreducibleChow.transfer_injective,
      `HodgeConjecture.ToricSupportedComparison.closedRealization,
      `HodgeConjecture.ToricSupportedComparison.closedRealization_zero_iff,
      `HodgeConjecture.ToricSupportedComparison.closedRealization_injective_iff,
      `HodgeConjecture.ToricSupportedComparison.SpansAt,
      `HodgeConjecture.ToricSupportedComparison.spansAt_iff,
      `HodgeConjecture.ToricSupportedComparison.closedRealization_injective,
      `HodgeConjecture.ToricSupportedComparison.closedRealization_injective_iff_orientation,
      `HodgeConjecture.ToricSupportedComparison.closedChowResidueEquiv,
      `HodgeConjecture.ToricSupportedComparison.closedChowResidueEquiv_apply,
      `HodgeConjecture.ToricSupportedComparison.unique_closed_representative,
      `HodgeConjecture.ToricSupportedComparison.transfer_injective_on_residues,
      `HodgeConjecture.ToricSupportedComparison.transfer_algebraic_of_one,
      `HodgeConjecture.ToricSupportedComparison.readsLeft_iff_one,
      `HodgeConjecture.ToricSupportedComparison.supported_sign_dichotomy,
      `HodgeConjecture.ProjectiveLineProjectedResidue.affine_principalRelations,
      `HodgeConjecture.ProjectiveLineProjectedResidue.affine_chow_zero,
      `HodgeConjecture.ProjectiveLineProjectedResidue.exists_infinity_multiple,
      `HodgeConjecture.ProjectiveLineProjectedResidue.eq_degree_smul_infinity,
      `HodgeConjecture.ProjectiveLineProjectedResidue.cycleClass_injective,
      `HodgeConjecture.ProjectiveLineProjectedResidue.chowResidueEquiv,
      `HodgeConjecture.ProjectiveLineProjectedResidue.chowResidueEquiv_apply,
      `HodgeConjecture.ProjectiveLineProjectedResidue.chowResidueEquiv_symm_apply,
      `HodgeConjecture.ProjectiveLineProjectedResidue.chowResidueEquiv_symm_generator,
      `HodgeConjecture.ProjectiveLineProjectedResidue.projection_unique_chow,
      `HodgeConjecture.ProductFiberResidueRepresentatives.fiber,
      `HodgeConjecture.ProductFiberResidueRepresentatives.fiber_closed,
      `HodgeConjecture.ProductFiberResidueRepresentatives.fiber_carries_second,
      `HodgeConjecture.ProductFiberResidueRepresentatives.fibers_disjoint,
      `HodgeConjecture.ProductFiberResidueRepresentatives.projection,
      `HodgeConjecture.ProductFiberResidueRepresentatives.constantMap,
      `HodgeConjecture.ProductFiberResidueRepresentatives.graph_test_zero,
      `HodgeConjecture.ProductFiberResidueRepresentatives.fiber_formula,
      `HodgeConjecture.ProductFiberResidueRepresentatives.projection_range,
      `HodgeConjecture.ProductFiberResidueRepresentatives.second_mem,
      `HodgeConjecture.ProductFiberResidueRepresentatives.second_ne_zero,
      `HodgeConjecture.ProductFiberResidueRepresentatives.first_not_mem,
      `HodgeConjecture.ProductFiberResidueRepresentatives.ruling,
      `HodgeConjecture.ProductFiberResidueRepresentatives.ruling_image,
      `HodgeConjecture.ProductFiberResidueRepresentatives.rulingEquiv,
      `HodgeConjecture.ProductFiberResidueRepresentatives.rulingEquiv_apply,
      `HodgeConjecture.ProductFiberResidueRepresentatives.representative_unique,
      `HodgeConjecture.ProductFiberResidueRepresentatives.rulingEquiv_symm_apply,
      `HodgeConjecture.ProductFiberResidueRepresentatives.realize_recovered,
      `HodgeConjecture.ProductFiberResidueRepresentatives.recover_realized,
      `HodgeConjecture.MonomialChart.specToProj_rescale,
      `HodgeConjecture.DiagonalTestCurve.powers,
      `HodgeConjecture.DiagonalTestCurve.evaluate,
      `HodgeConjecture.DiagonalTestCurve.evaluate_single,
      `HodgeConjecture.DiagonalTestCurve.evaluate_forward,
      `HodgeConjecture.DiagonalTestCurve.evaluate_reverse,
      `HodgeConjecture.DiagonalTestCurve.evaluate_diagonal,
      `HodgeConjecture.DiagonalTestCurve.chartMap,
      `HodgeConjecture.DiagonalTestCurve.chartMap_over,
      `HodgeConjecture.DiagonalTestCurve.laurent,
      `HodgeConjecture.DiagonalTestCurve.reversed,
      `HodgeConjecture.DiagonalTestCurve.laurent_single,
      `HodgeConjecture.DiagonalTestCurve.reversed_single,
      `HodgeConjecture.DiagonalTestCurve.rescale,
      `HodgeConjecture.DiagonalTestCurve.overlap,
      `HodgeConjecture.DiagonalTestCurve.onChart,
      `HodgeConjecture.DiagonalTestCurve.withCharts,
      `HodgeConjecture.DiagonalTestCurve.curve,
      `HodgeConjecture.DiagonalTestCurve.x_curve,
      `HodgeConjecture.DiagonalTestCurve.y_curve,
      `HodgeConjecture.DiagonalTestCurve.curve_over,
      `HodgeConjecture.ProjectiveLineResidueSign.swapWithCharts,
      `HodgeConjecture.ProjectiveLineResidueSign.swap,
      `HodgeConjecture.ProjectiveLineResidueSign.x_swap,
      `HodgeConjecture.ProjectiveLineResidueSign.y_swap,
      `HodgeConjecture.ProjectiveLineResidueSign.swap_twice,
      `HodgeConjecture.ProjectiveLineResidueSign.coordinateSwap,
      `HodgeConjecture.ProjectiveLineResidueSign.swap_over_base,
      `HodgeConjecture.ProjectiveLineResidueSign.reciprocal_is_swap,
      `HodgeConjecture.ProjectiveLineResidueSign.swap_infinity,
      `HodgeConjecture.ProjectiveLineResidueSign.swap_nongeneric,
      `HodgeConjecture.ProjectiveLineResidueSign.swap_degree,
      `HodgeConjecture.ProjectiveLineResidueSign.chowSwap,
      `HodgeConjecture.ProjectiveLineResidueSign.chowSwap_point,
      `HodgeConjecture.ProjectiveLineResidueSign.chowSwap_infinity,
      `HodgeConjecture.ProjectiveLineResidueSign.chowSwap_apply,
      `HodgeConjecture.ProjectiveLineResidueSign.residueSwap,
      `HodgeConjecture.ProjectiveLineResidueSign.residueSwap_apply,
      `HodgeConjecture.ProjectiveLineResidueSign.chowResidue_swap,
      `HodgeConjecture.ProjectiveLineResidueSign.residueSwap_sign,
      `HodgeConjecture.ProjectiveLineResidueSign.residueSwap_average,
      `HodgeConjecture.ProjectiveLineResidueSign.pointLift,
      `HodgeConjecture.ProjectiveLineResidueSign.forget_pointLift,
      `HodgeConjecture.ProjectiveLineResidueSign.unique_pointLift,
      `HodgeConjecture.ProjectiveLineResidueSign.preimage_point,
      `HodgeConjecture.ProjectiveLineResidueSign.pullback_pointLift,
      `HodgeConjecture.ProjectiveLineResidueSign.zero_infinity_residue,
      `HodgeConjecture.ToricLineTest.pullback_swap_of_homotopy,
      `HodgeConjecture.ToricLineTest.pullback_swap,
      `HodgeConjecture.ToricLineTest.pointClass,
      `HodgeConjecture.ToricLineTest.forget_pointClass,
      `HodgeConjecture.ToricLineTest.pullback_eq_iff_point_mod_residue,
      `HodgeConjecture.ToricLineTest.pullback_ne_zero_of_point_mod_residue,
      `HodgeConjecture.ToricLineTest.pullback_ne_zero_of_point,
      `HodgeConjecture.ToricSupportedComparison.difference_boundary_iff,
      `HodgeConjecture.ToricSupportedComparison.sum_boundary_iff,
      `HodgeConjecture.ToricSupportedComparison.fundamentalLift,
      `HodgeConjecture.ToricSupportedComparison.forget_fundamentalLift,
      `HodgeConjecture.ToricSupportedComparison.overlap_le_fundamental,
      `HodgeConjecture.ToricSupportedComparison.fundamental_mem_of_overlap,
      `HodgeConjecture.ToricSupportedComparison.readsLeft_iff_fundamental,
      `HodgeConjecture.ToricSupportedComparison.supportedPlus_iff_difference,
      `HodgeConjecture.ToricSupportedComparison.supportedMinus_iff_sum,
      `HodgeConjecture.ToricSupportedComparison.supportedMinus_eq_bot_of_sum,
      `HodgeConjecture.ToricSupportedComparison.supportedPlus_eq_bot_of_difference,
      `HodgeConjecture.ToricSupportedComparison.OnOpposites,
      `HodgeConjecture.ToricSupportedComparison.quadratic_zero_iff_edge_neg,
      `HodgeConjecture.ToricSupportedComparison.cubic_zero_iff_edge_eq,
      `HodgeConjecture.ToricSupportedComparison.quadratic_vanishes_of_no_plus,
      `HodgeConjecture.ToricSupportedComparison.cubic_vanishes_of_no_minus,
      `HodgeConjecture.ToricSupportedComparison.edge_neg_of_no_plus,
      `HodgeConjecture.ToricSupportedComparison.edge_eq_of_no_minus,
      `HodgeConjecture.ToricSupportedComparison.edge_eq_or_neg_of_proportional,
      `HodgeConjecture.DiagonalTestCurve.intertwines,
      `HodgeConjecture.DiagonalTestCurve.analytic,
      `HodgeConjecture.DiagonalTestCurve.chartMap_mono,
      `HodgeConjecture.DiagonalTestCurve.analytic_finite_injective,
      `HodgeConjecture.DiagonalTestCurve.analytic_swap,
      `HodgeConjecture.DiagonalTestCurve.pullback_swap,
      `HodgeConjecture.DiagonalTestCurve.pullback_negative,
      `HodgeConjecture.ToricSupportedComparison.no_minus_of_curve,
      `HodgeConjecture.ToricSupportedComparison.fixed_of_curve,
      `HodgeConjecture.ToricSupportedComparison.no_minus_of_point_intersection,
      `HodgeConjecture.DiagonalToric.meets_chart_of_relabel,
      `HodgeConjecture.DiagonalToric.closure_inter_chart_of_relabel,
      `HodgeConjecture.DiagonalToric.meets_chart_of_reparametrization,
      `HodgeConjecture.DiagonalToric.meets_chart_closure_range_of_reparametrization,
      `HodgeConjecture.ToricResidualExclusion.RelabelsProbe,
      `HodgeConjecture.ToricResidualExclusion.relabelsProbe_of_deck,
      `HodgeConjecture.ToricResidualExclusion.RelabelsQuadratics,
      `HodgeConjecture.ToricResidualExclusion.QuadraticsDescend,
      `HodgeConjecture.ToricResidualExclusion.quadraticsDescend_of_trace,
      `HodgeConjecture.ToricResidualExclusion.quadraticsDescend_of_two,
      `HodgeConjecture.ToricResidualExclusion.probe_not_stable,
      `HodgeConjecture.ToricResidualExclusion.probe_survivor_moves,
      `HodgeConjecture.ToricResidualExclusion.quadratic_survivor_moves,
      `HodgeConjecture.ToricResidualExclusion.quadraticsDescend_iff,
      `HodgeConjecture.ToricResidualExclusion.vanishes_of_two_sheet_transport,
      `HodgeConjecture.ToricResidualExclusion.sheetPerm,
      `HodgeConjecture.ToricResidualExclusion.sheetPerm_transitive,
      `HodgeConjecture.ToricResidualExclusion.quadratic_zero_of_sheet_descent,
      `HodgeConjecture.SheetSymmetryTest.total,
      `HodgeConjecture.SheetSymmetryTest.total_apply,
      `HodgeConjecture.SheetSymmetryTest.total_edge,
      `HodgeConjecture.SheetSymmetryTest.total_relabel,
      `HodgeConjecture.SheetSymmetryTest.obstruction_zero_iff,
      `HodgeConjecture.SheetSymmetryTest.obstruction_edge_relabel,
      `HodgeConjecture.SheetSymmetryTest.total_covers,
      `HodgeConjecture.SheetSymmetryTest.cubic_vanishes,
      `HodgeConjecture.SheetSymmetryTest.total_quadratic,
      `HodgeConjecture.SheetSymmetryTest.quadratic_survives,
      `HodgeConjecture.SheetSymmetryTest.not_vanishes,
      `HodgeConjecture.SheetSymmetryTest.vertex_fails_intersection,
      `HodgeConjecture.ToricResidualExclusion.quadraticsDescend_of_graph_average,
      `HodgeConjecture.ToricSupportedComparison.vanishes_of_sheet_descent,
      `HodgeConjecture.GeometricHodge.at_of_pair_stabilizers,
      `HodgeConjecture.GeometricHodge.at_of_galois_sheets,
      `HodgeConjecture.DiagonalToric.vertexEval_gradedRelabel,
      `HodgeConjecture.DiagonalToric.vertex_relabel,
      `HodgeConjecture.DiagonalToric.supported_vertex,
      `HodgeConjecture.DiagonalToric.HasSheetLabel,
      `HodgeConjecture.DiagonalToric.no_sheetLabel_of_connected,
      `HodgeConjecture.DiagonalToric.boundary_source_unique,
      `HodgeConjecture.DiagonalToric.sheetLabel_of_boundary,
      `HodgeConjecture.DiagonalToric.exists_vertex_map_of_sheetLabel,
      `HodgeConjecture.SplitDeckSupport.orbit,
      `HodgeConjecture.SplitDeckSupport.orbit_component,
      `HodgeConjecture.SplitDeckSupport.orbit_supported,
      `HodgeConjecture.SplitDeckSupport.orbit_deck,
      `HodgeConjecture.SplitDeckSupport.orbit_flip,
      `HodgeConjecture.SplitDeckSupport.orbit_closure_not_irreducible,
      `HodgeConjecture.SplitDeckSupport.support,
      `HodgeConjecture.SplitDeckSupport.relabels,
      `HodgeConjecture.ToricResidualExclusion.not_mem_negated_of_fixed,
      `HodgeConjecture.ToricResidualExclusion.supported_unique_of_all_flips,
      `HodgeConjecture.ToricResidualExclusion.DeckTransports,
      `HodgeConjecture.ToricResidualExclusion.DeckTransports.relabels,
      `HodgeConjecture.ToricResidualExclusion.PreservesPair,
      `HodgeConjecture.ToricResidualExclusion.signed_probe_of_survivor,
      `HodgeConjecture.ToricResidualExclusion.fixed_map_of_survivor,
      `HodgeConjecture.ToricResidualExclusion.vanishes_of_no_sheetLabel,
      `HodgeConjecture.ToricResidualExclusion.vanishes_of_connected_deck,
      `HodgeConjecture.ToricResidualExclusion.supportOfFixed,
      `HodgeConjecture.ToricResidualExclusion.exists_deckSupport_iff,
      `HodgeConjecture.ToricResidualExclusion.one_arrow_on_closure,
      `HodgeConjecture.ToricResidualExclusion.survivor_forces_two_fixed_labels,
      `HodgeConjecture.ToricResidualExclusion.SmallPairFixedSets,
      `HodgeConjecture.ToricResidualExclusion.vanishes_of_pair_stabilizers,
      `HodgeConjecture.ToricResidualExclusion.smallPairFixedSets_of_swaps,
      `HodgeConjecture.ToricResidualExclusion.smallPairFixedSets_of_involutions,
      `HodgeConjecture.ToricResidualExclusion.smallPairFixedSets_of_galois_involutions,
      `HodgeConjecture.ToricResidualExclusion.full_transport_iff_vanishes]
  for name in declarations do
    unless (env.find? name).isSome do
      throwError "Missing declaration {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms.toList do
      unless permitted.contains ax do
        throwError "Unexpected axiom {ax} in {name}"
  logInfo m!"PASS standard axiom boundary on {declarations.length} named declarations"

end
