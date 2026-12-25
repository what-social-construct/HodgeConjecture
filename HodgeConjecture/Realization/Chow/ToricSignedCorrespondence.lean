module

public import HodgeConjecture.Realization.Chow.ToricStableResidual
public import HodgeConjecture.Realization.Chow.ToricSignedProjector
public import HodgeConjecture.Realization.Chow.Examples.SplitChowAction
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# A Chow correspondence on the split scheme of ordered pairs

The signed selector is realized by a convolution idempotent on the
pair scheme. Its image is exactly a given residual subspace if and
only if the latter is stable under the label flips and transpose.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.SplitResidualProbes

open SplitChowCorrespondence SplitZeroCycles SplitDiagonalAction SplitChowTranspose

universe u

variable (K : Type u) [Field K] {I : Type u} [Fintype I] [DecidableEq I]

/-- The geometric action on the split scheme of pairs is faithful and full. -/
def pairActionEquiv (I : Type u) [Fintype I] [DecidableEq I] :
    EndAlgebra K (I × I) ≃ₐ[ℚ] Module.End ℚ (EndAlgebra K I) :=
  ((matrixAlgEquiv K (I × I)).trans Matrix.toLinAlgEquiv').trans
    ((chowCoordinates K (I × I) ℚ).symm.conjAlgEquiv ℚ)

theorem pairActionEquiv_apply (c : EndAlgebra K (I × I)) (x : EndAlgebra K I) :
    pairActionEquiv K I c x = action K c x := by
  apply (chowCoordinates K (I × I) ℚ).injective
  rw [chowCoordinates_action]
  change chowCoordinates K (I × I) ℚ ((chowCoordinates K (I × I) ℚ).symm
    ((matrixCoordinates K (I × I) (I × I) c).mulVec (chowCoordinates K (I × I) ℚ x))) = _
  rw [LinearEquiv.apply_symm_apply]

variable (U : Submodule ℚ (EndAlgebra K I))

def signedCorrespondence : EndAlgebra K (I × I) :=
  (pairActionEquiv K I).symm (signedProjection K U)

theorem signedCorrespondence_idempotent : IsIdempotentElem (signedCorrespondence K U) := by
  apply (pairActionEquiv K I).injective
  rw [map_mul, signedCorrespondence, AlgEquiv.apply_symm_apply]
  exact signedProjection_idempotent K U

theorem action_signedCorrespondence (x : EndAlgebra K I) :
    action K (signedCorrespondence K U) x = signedProjection K U x := by
  rw [← pairActionEquiv_apply, signedCorrespondence, AlgEquiv.apply_symm_apply]

/-- The stability conditions concern the chosen subspace alone. -/
def Stable : Prop :=
  (∀ t : I, ∀ x ∈ U, conjugate K (SplitDiagonalAction.flip t) x ∈ U) ∧
  (∀ x ∈ U, reverseMap K x ∈ U)

theorem generator_flip {x : EndAlgebra K I} (hx : x ∈ generators K I) (t : I) :
    conjugate K (SplitDiagonalAction.flip t) x = x ∨
      conjugate K (SplitDiagonalAction.flip t) x = -x := by
  obtain ⟨i,j,hij,h⟩ := hx
  let F := conjugate K (SplitDiagonalAction.flip t)
  have hh : (F (edge K i j) = edge K i j ∧ F (edge K j i) = edge K j i) ∨
      (F (edge K i j) = -edge K i j ∧ F (edge K j i) = -edge K j i) := by
    by_cases hi : i = t
    · subst t
      right
      simp [F, conjugate_edge, SplitDiagonalAction.flip, hij.symm]
    by_cases hj : j = t
    · subst t
      right
      simp [F, conjugate_edge, SplitDiagonalAction.flip, hij]
    left
    simp [F, conjugate_edge, SplitDiagonalAction.flip, hi, hj]
  change F x = x ∨ F x = -x
  rcases h with rfl | rfl
  · rw [quadratic_eq K hij, map_neg, map_add]
    rcases hh with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact .inl (by rw [h₁, h₂])
    · exact .inr (by rw [h₁, h₂, ← neg_add])
  · rw [cubic_eq K hij, map_sub]
    rcases hh with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact .inl (by rw [h₁, h₂])
    · exact .inr (by rw [h₁, h₂, neg_sub_neg, neg_sub])

theorem generator_reverse {x : EndAlgebra K I} (hx : x ∈ generators K I) :
    reverseMap K x = x ∨ reverseMap K x = -x := by
  obtain ⟨i,j,hij,rfl | rfl⟩ := hx
  · exact .inl (reverse_quadratic K hij)
  · exact .inr (reverse_cubic K hij)

/-- Stability is precisely the condition for no part of U to be lost
when projecting onto the signed lines contained in U. -/
theorem range_signedProjection_iff (hu : U ≤ residual K I) :
    LinearMap.range (signedProjection K U) = U ↔ Stable K U := by
  rw [range_signedProjection]
  constructor
  · intro he
    have stable (F : Module.End ℚ (EndAlgebra K I))
        (h : ∀ x ∈ generators K I, F x = x ∨ F x = -x) :
        ∀ x ∈ U, F x ∈ U := by
      change U ≤ U.comap F
      conv_lhs => rw [← he]
      apply Submodule.span_le.mpr
      rintro x ⟨hx,hx'⟩
      change F x ∈ U
      rcases h x hx with e | e
      · rwa [e]
      · rw [e]
        exact U.neg_mem hx'
    exact ⟨fun t ↦ stable (conjugate K (SplitDiagonalAction.flip t)).toLinearEquiv.toLinearMap
      (fun _ hx ↦ generator_flip K hx t), stable (reverseMap K) (fun _ hx ↦ generator_reverse K hx)⟩
  · exact fun h ↦ (stable_eq_span K hu h.1 h.2).symm

theorem exists_action_iff (hu : U ≤ residual K I) (hs : Stable K U) (x : EndAlgebra K I) :
    (∃ y : EndAlgebra K I, action K (signedCorrespondence K U) y = x) ↔ x ∈ U := by
  simp only [action_signedCorrespondence]
  change x ∈ LinearMap.range (signedProjection K U) ↔ _
  rw [(range_signedProjection_iff K U hu).mpr hs]

end HodgeConjecture.SplitResidualProbes
