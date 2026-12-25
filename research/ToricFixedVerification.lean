module

public import HodgeConjecture.Realization.ToricFixedHodge
public import HodgeConjecture.Realization.Betti.QuadricRestricted
public import Lean.Util.CollectAxioms

/-!
# Fixed vertices and signed Chow correspondences

The quadric example uses the specialization kernel. It makes no
identification of that kernel with a Hodge subspace.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory HodgeConjecture
open SplitChowCorrespondence SplitResidualProbes

section

open ToricResidualExclusion DiagonalToric ProjectiveToric DiagonalWeights

example {Y : Scheme.{0}} (f : Y ⟶ variety ℚ (Fin 3)) (h : ∀ y, supported ℚ (f y) 0 1)
    (ha : f ≫ flipAction 0 = f) (hb : f ≫ flipAction 1 = f) :
    f = (f ≫ structureMap weight ℚ) ≫ vertex ℚ (by decide : (0 : Fin 3) ≠ 1) :=
  (fixed_on_chart_iff_vertex (by decide : (0 : Fin 3) ≠ 1) f h).mp ⟨ha, hb⟩

example (x : EndAlgebra ℚ (Fin 1)) :
    action ℚ (signedCorrespondence ℚ (residual ℚ (Fin 1))) x = 0 := by
  rw [action_signedCorrespondence, residual_eq_bot]
  have h := LinearMap.mem_range_self (signedProjection ℚ (⊥ : Submodule ℚ
    (EndAlgebra ℚ (Fin 1)))) x
  rw [range_signedProjection] at h
  exact (show Submodule.span ℚ (generators ℚ (Fin 1) ∩
      ((⊥ : Submodule ℚ (EndAlgebra ℚ (Fin 1))) : Set _)) ≤ ⊥ from
    Submodule.span_le.mpr fun _ hx ↦ hx.2) h

-- A single orientation is preserved by signs and lost under reversal.
example : LinearMap.range (signedProjection ℚ (Submodule.span ℚ {edge ℚ false true})) ≠
    Submodule.span ℚ {edge ℚ false true} := by
  have hu : Submodule.span ℚ {edge ℚ false true} ≤ residual ℚ Bool :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr
      (SplitDiagonalAction.edge_mem_residual ℚ (by decide))
  intro he
  have hs := (range_signedProjection_iff ℚ _ hu).mp he
  have hr := hs.2 _ (Submodule.subset_span (Set.mem_singleton (edge ℚ false true)))
  rw [SplitChowTranspose.reverse_edge] at hr
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hr
  have h := congrArg (fun x ↦ matrixAlgEquiv ℚ Bool x false true) ha
  simp only [map_smul, Matrix.smul_apply, edge_entries] at h
  simp at h

-- A constant vertex satisfies the two basic support laws for any comparison.
example {Z H : Type*} [AddCommGroup Z] [Module ℚ Z] [AddCommGroup H] [Module ℚ H]
    (cl : Z →ₗ[ℚ] H) (L : EndAlgebra ℚ Bool →ₗ[ℚ] H) :
    Nonempty (Support ℚ cl L (Spec (.of ℚ))) := by
  refine ⟨⟨fun _ _ ↦ vertex ℚ (by decide : false ≠ true), fun _ _ ↦ rfl, ?_⟩⟩
  intro t x hx ha hb
  exact vertex_act ℚ (by decide : false ≠ true) (flipCharacter t)

end

section

open QuadricRulingRepresentatives (betti)
open QuadricSpecialization (specialize)
open QuadricRulingTransport (cubic_specialization quadratic_specialization)
open QuadricSheetExchange (cubic_eq_neg_alt range_residual_eq)
open QuadricResidualTransport (alternating_source)

local notation "U" => residual ℂ Bool ⊓ Submodule.comap betti (LinearMap.ker specialize)

private theorem cubic_mem : cubic ℂ false true ∈ U := by
  refine ⟨?_, cubic_specialization.2⟩
  rw [residual_eq_span]
  exact Submodule.subset_span ⟨false, true, by decide, Or.inr rfl⟩

example : LinearMap.range (signedProjection ℂ U) = U := by
  rw [range_signedProjection]
  refine le_antisymm (Submodule.span_le.mpr fun _ hx ↦ hx.2) ?_
  have hc : cubic ℂ false true ∈ Submodule.span ℚ (generators ℂ Bool ∩ (U : Set _)) :=
    Submodule.subset_span ⟨⟨false, true, by decide, Or.inr rfl⟩, cubic_mem⟩
  rw [cubic_eq_neg_alt, Submodule.neg_mem_iff] at hc
  conv_lhs => rw [← range_residual_eq, alternating_source]
  exact (Submodule.span_singleton_le_iff_mem _ _).mpr hc

example :
    action ℂ (signedCorrespondence ℂ U) (edge ℂ false true) =
      (-1 / 2 : ℚ) • cubic ℂ false true := by
  have hq : quadratic ℂ false true ∉ U := fun h ↦ quadratic_specialization h.2
  rw [action_signedCorrespondence, signedProjection_edge ℂ U (by decide : false ≠ true),
    selectedProbe, ite_eq_right hq, selectedProbe, ite_eq_left cubic_mem, zero_add]

end

open Lean Elab Command in
run_cmd do
  let env ← Lean.getEnv
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  let declarations := [
      `HodgeConjecture.ToricResidualExclusion.fixed_on_chart_iff_vertex,
      `HodgeConjecture.ToricResidualExclusion.fixed_iff_unique_vertex,
      `HodgeConjecture.ToricResidualExclusion.FixedFamily,
      `HodgeConjecture.ToricResidualExclusion.exists_unique_fixed_family,
      `HodgeConjecture.ToricResidualExclusion.exists_unique_vertex_labels,
      `HodgeConjecture.ToricResidualExclusion.fixedFamilyEquiv,
      `HodgeConjecture.ToricResidualExclusion.fixedFamilyEquiv_supported,
      `HodgeConjecture.ToricResidualExclusion.fixed_iff_all_characters,
      `HodgeConjecture.ToricResidualExclusion.fixedFamilyEquiv_comp,
      `HodgeConjecture.SplitResidualProbes.stable_eq_span,
      `HodgeConjecture.SplitResidualProbes.vanishes_on_stable_iff,
      `HodgeConjecture.SplitResidualProbes.selectedProbe,
      `HodgeConjecture.SplitResidualProbes.signedProjection,
      `HodgeConjecture.SplitResidualProbes.signedProjection_diagonal,
      `HodgeConjecture.SplitResidualProbes.signedProjection_edge,
      `HodgeConjecture.SplitResidualProbes.signedProjection_quadratic,
      `HodgeConjecture.SplitResidualProbes.signedProjection_cubic,
      `HodgeConjecture.SplitResidualProbes.range_signedProjection,
      `HodgeConjecture.SplitResidualProbes.signedProjection_idempotent,
      `HodgeConjecture.SplitResidualProbes.pairActionEquiv,
      `HodgeConjecture.SplitResidualProbes.pairActionEquiv_apply,
      `HodgeConjecture.SplitResidualProbes.signedCorrespondence,
      `HodgeConjecture.SplitResidualProbes.signedCorrespondence_idempotent,
      `HodgeConjecture.SplitResidualProbes.action_signedCorrespondence,
      `HodgeConjecture.SplitResidualProbes.Stable,
      `HodgeConjecture.SplitResidualProbes.generator_flip,
      `HodgeConjecture.SplitResidualProbes.generator_reverse,
      `HodgeConjecture.SplitResidualProbes.range_signedProjection_iff,
      `HodgeConjecture.SplitResidualProbes.exists_action_iff,
      `HodgeConjecture.RestrictedVariations.exists_compatible_section,
      `HodgeConjecture.ToricResidualExclusion.generator_fixed,
      `HodgeConjecture.ToricResidualExclusion.generator_vertex,
      `HodgeConjecture.ToricResidualExclusion.generator_separated,
      `HodgeConjecture.GeometricHodge.signed_projector_image,
      `HodgeConjecture.GeometricHodge.signed_correction_square,
      `HodgeConjecture.GeometricHodge.at_iff_signed_correspondence,
      `HodgeConjecture.GeometricHodge.at_iff_signed_probes,
      `HodgeConjecture.GeometricHodge.counterexample_forces_signed_vertex,
      `HodgeConjecture.GeometricHodge.at_of_signed_intersections]
  for name in declarations do
    unless (env.find? name).isSome do
      throwError "Missing declaration {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms.toList do
      unless permitted.contains ax do
        throwError "Unexpected axiom {ax} in {name}"
  logInfo m!"PASS standard axiom boundary on {declarations.length} named declarations"

end
