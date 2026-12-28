module

public import HodgeConjecture.Realization.Chow.ToricSignedExchange
public import HodgeConjecture.LinearAlgebra.InvolutionSplitting
import Mathlib.Tactic.Module

/-!
# The alternating Chow projector on the split scheme of ordered pairs

After selecting signed lines, project to the negative eigenspace of
factor exchange. The resulting correspondence cuts out precisely the
span of the selected cubic probes. For a stable residual subspace this
is its whole alternating part.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.SplitResidualProbes

open SplitChowCorrespondence SplitChowTranspose InvolutionSplitting

universe u

variable (K : Type u) [Field K] {I : Type u} [Fintype I] [DecidableEq I]
    (U : Submodule ℚ (EndAlgebra K I))

/-- The alternating summand of the selector. -/
def alternatingProjection : Module.End ℚ (EndAlgebra K I) :=
  (sign (reverseMap K)).comp (signedProjection K U)

private theorem sign_of_anti {x : EndAlgebra K I} (h : reverseMap K x = -x) :
    sign (reverseMap K) x = x := by
  rw [sign_apply, h]
  module

theorem alternatingProjection_diagonal (i : I) :
    alternatingProjection K U (edge K i i) = 0 := by
  rw [alternatingProjection, LinearMap.comp_apply, signedProjection_diagonal, map_zero]

theorem alternatingProjection_quadratic {i j : I} (hij : i ≠ j) :
    alternatingProjection K U (quadratic K i j) = 0 := by
  rw [alternatingProjection, LinearMap.comp_apply, signedProjection_quadratic K U hij,
    selectedProbe]
  split
  · rw [sign_apply, reverse_quadratic K hij, sub_self, smul_zero]
  · exact map_zero _

theorem alternatingProjection_cubic {i j : I} (hij : i ≠ j) :
    alternatingProjection K U (cubic K i j) = selectedProbe K U (cubic K i j) := by
  rw [alternatingProjection, LinearMap.comp_apply, signedProjection_cubic K U hij,
    selectedProbe]
  split
  · exact sign_of_anti K (reverse_cubic K hij)
  · exact map_zero _

theorem alternatingProjection_edge {i j : I} (hij : i ≠ j) :
    alternatingProjection K U (edge K i j) =
      (-1 / 2 : ℚ) • selectedProbe K U (cubic K i j) := by
  rw [edge_reconstruction K hij, map_smul, map_add, alternatingProjection_quadratic K U hij,
    alternatingProjection_cubic K U hij, zero_add]

theorem reverseMap_alternatingProjection (x : EndAlgebra K I) :
    reverseMap K (alternatingProjection K U x) = -alternatingProjection K U x := by
  rw [alternatingProjection, LinearMap.comp_apply, sign_apply, map_smul, map_sub,
    reverse_reverse, ← neg_sub, smul_neg]

theorem alternatingProjection_reverseMap (x : EndAlgebra K I) :
    alternatingProjection K U (reverseMap K x) = -alternatingProjection K U x := by
  rw [← reverseMap_alternatingProjection K U x, alternatingProjection, LinearMap.comp_apply,
    LinearMap.comp_apply, signedProjection_reverseMap, sign_apply, sign_apply, map_smul, map_sub]

theorem signedProjection_alternatingProjection (x : EndAlgebra K I) :
    signedProjection K U (alternatingProjection K U x) = alternatingProjection K U x := by
  have he : signedProjection K U (signedProjection K U x) = signedProjection K U x :=
    LinearMap.congr_fun (signedProjection_idempotent K U) x
  rw [alternatingProjection, LinearMap.comp_apply,
    sign_natural _ (signedProjection_reverseMap K U), he]

theorem alternatingProjection_idempotent : IsIdempotentElem (alternatingProjection K U) := by
  apply LinearMap.ext
  intro x
  change sign (reverseMap K) (signedProjection K U (alternatingProjection K U x)) = _
  rw [signedProjection_alternatingProjection]
  exact sign_of_anti K (reverseMap_alternatingProjection K U x)

/-- For arbitrary U, each cubic is retained exactly when it belongs to U. -/
theorem range_alternatingProjection :
    LinearMap.range (alternatingProjection K U) =
      Submodule.span ℚ ({x | ∃ i j : I, i ≠ j ∧ x = cubic K i j} ∩ (U : Set _)) := by
  apply le_antisymm
  · rw [alternatingProjection, LinearMap.range_comp, range_signedProjection, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, ⟨⟨i, j, hij, rfl | rfl⟩, hx⟩, rfl⟩
    · rw [sign_apply, reverse_quadratic K hij, sub_self, smul_zero]
      exact Submodule.zero_mem _
    · rw [sign_of_anti K (reverse_cubic K hij)]
      exact Submodule.subset_span ⟨⟨i, j, hij, rfl⟩, hx⟩
  · apply Submodule.span_le.mpr
    rintro x ⟨⟨i, j, hij, rfl⟩, hx⟩
    change cubic K i j ∈ U at hx
    refine ⟨cubic K i j, ?_⟩
    rw [alternatingProjection_cubic K U hij, selectedProbe, ite_eq_left hx]

/-- Test any comparison on the alternating image using only selected cubics. -/
theorem comp_alternatingProjection_eq_zero_iff {W : Type*} [AddCommGroup W] [Module ℚ W]
    (q : EndAlgebra K I →ₗ[ℚ] W) :
    q.comp (alternatingProjection K U) = 0 ↔
      ∀ i j : I, i ≠ j → cubic K i j ∈ U → q (cubic K i j) = 0 := by
  rw [← LinearMap.range_le_ker_iff, range_alternatingProjection, Submodule.span_le]
  constructor
  · exact fun h i j hij hx ↦ h ⟨⟨i, j, hij, rfl⟩, hx⟩
  · rintro h _ ⟨⟨i, j, hij, rfl⟩, hx⟩
    exact h i j hij hx

/-- Stability identifies the selected cubic span with the anti-fixed part of U. -/
theorem range_alternatingProjection_of_stable (hu : U ≤ residual K I) (hs : Stable K U) :
    LinearMap.range (alternatingProjection K U) = U ⊓ LinearMap.ker (1 + reverseMap K) := by
  conv_rhs => rw [← (range_signedProjection_iff K U hu).mpr hs]
  ext x
  rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨⟨_, signedProjection_alternatingProjection K U y⟩,
      by rw [reverseMap_alternatingProjection, add_neg_cancel]⟩
  · rintro ⟨⟨y, rfl⟩, he⟩
    exact ⟨y, sign_of_anti K (neg_eq_of_add_eq_zero_right he).symm⟩

/-- The alternating projector represented by a Chow correspondence on pairs. -/
def alternatingCorrespondence : EndAlgebra K (I × I) :=
  (pairActionEquiv K I).symm (alternatingProjection K U)

theorem alternatingCorrespondence_idempotent :
    IsIdempotentElem (alternatingCorrespondence K U) := by
  apply (pairActionEquiv K I).injective
  rw [map_mul, alternatingCorrespondence, AlgEquiv.apply_symm_apply]
  exact alternatingProjection_idempotent K U

theorem action_alternatingCorrespondence (x : EndAlgebra K I) :
    action K (alternatingCorrespondence K U) x = alternatingProjection K U x := by
  rw [← pairActionEquiv_apply, alternatingCorrespondence, AlgEquiv.apply_symm_apply]

theorem pairExchange_alternatingCorrespondence :
    pairExchange K (alternatingCorrespondence K U) = alternatingCorrespondence K U := by
  apply (pairExchange_fixed_iff K _).mpr
  intro x
  rw [action_alternatingCorrespondence, action_alternatingCorrespondence,
    alternatingProjection_reverseMap, reverseMap_alternatingProjection]

end HodgeConjecture.SplitResidualProbes
