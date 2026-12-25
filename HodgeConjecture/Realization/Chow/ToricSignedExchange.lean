module

public import HodgeConjecture.Realization.Chow.ToricSignedCorrespondence

/-!
# Exchange of factors for the signed Chow correspondence

The selector commutes with reversal and each single-label flip, even
when its image is smaller than the prescribed subspace. Pulling a Chow
correspondence on pairs back along simultaneous reversal of the input
and output pairs conjugates the action by reversal. Thus the signed
correspondence is fixed by this geometric pullback.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.SplitResidualProbes

open SplitChowCorrespondence SplitZeroCycles SplitChowTranspose SplitDiagonalAction

universe u

variable (K : Type u) [Field K] {I : Type u} [Fintype I] [DecidableEq I]
  (U : Submodule ℚ (EndAlgebra K I))

private theorem signedProjection_commutes (F : Module.End ℚ (EndAlgebra K I))
    (hd : ∀ i : I, F (edge K i i) = edge K i i)
    (hg : ∀ x ∈ generators K I, F x = x ∨ F x = -x) (x : EndAlgebra K I) :
    signedProjection K U (F x) = F (signedProjection K U x) := by
  have hs (z : EndAlgebra K I) (hz : z ∈ generators K I) :
      signedProjection K U (F z) = F (signedProjection K U z) := by
    have h : signedProjection K U z = selectedProbe K U z := by
      obtain ⟨i, j, hij, rfl | rfl⟩ := hz
      · exact signedProjection_quadratic K U hij
      · exact signedProjection_cubic K U hij
    rcases hg z hz with he | he
    · rw [he, h, selectedProbe]
      split <;> first | exact he.symm | exact (map_zero F).symm
    · rw [he, map_neg, h, selectedProbe]
      split
      · exact he.symm
      · rw [neg_zero, map_zero]
  have he (i j : I) :
      signedProjection K U (F (edge K i j)) = F (signedProjection K U (edge K i j)) := by
    by_cases hij : i = j
    · subst j
      rw [hd, signedProjection_diagonal, map_zero]
    rw [edge_reconstruction K hij]
    simp only [map_smul, map_add, hs _ ⟨i, j, hij, .inl rfl⟩, hs _ ⟨i, j, hij, .inr rfl⟩]
  rw [expand_edges K x]
  simp only [map_sum, map_smul, he]

theorem signedProjection_reverseMap (x : EndAlgebra K I) :
    signedProjection K U (reverseMap K x) = reverseMap K (signedProjection K U x) :=
  signedProjection_commutes K U (reverseMap K) (fun i ↦ reverse_edge K i i)
    (fun _ hx ↦ generator_reverse K hx) x

theorem signedProjection_flip (t : I) (x : EndAlgebra K I) :
    signedProjection K U (conjugate K (SplitDiagonalAction.flip t) x) =
      conjugate K (SplitDiagonalAction.flip t) (signedProjection K U x) := by
  let u := SplitDiagonalAction.flip t
  refine signedProjection_commutes K U (conjugate K u).toLinearEquiv.toLinearMap ?_
    (fun _ hx ↦ generator_flip K hx t) x
  intro i
  change conjugate K u (edge K i i) = _
  rw [conjugate_edge, div_self (u i).ne_zero, one_smul]

/-- Exchange both factors of the input pair and both factors of the output pair. -/
def pairExchange : Module.End ℚ (EndAlgebra K (I × I)) :=
  chowPullback K ℚ (Prod.map Prod.swap Prod.swap : (I × I) × (I × I) → (I × I) × (I × I))

private theorem pairActionEquiv_edge (c : EndAlgebra K (I × I)) (i j a b : I) :
    matrixAlgEquiv K I (pairActionEquiv K I c (edge K i j)) b a =
      matrixAlgEquiv K (I × I) c (a,b) (i,j) := by
  rw [pairActionEquiv_apply]
  change chowCoordinates K (I × I) ℚ (action K c (pointCorrespondence K i j)) (a,b) = _
  rw [chowCoordinates_action, pointCorrespondence, chowCoordinates_pointCycle,
    Matrix.mulVec_single_one]
  rfl

/-- The geometric pullback acts by conjugation on the full pair action. -/
theorem pairActionEquiv_exchange (c : EndAlgebra K (I × I)) (x : EndAlgebra K I) :
    pairActionEquiv K I (pairExchange K c) x =
      reverseMap K (pairActionEquiv K I c (reverseMap K x)) := by
  have h (i j : I) : pairActionEquiv K I (pairExchange K c) (edge K i j) =
      reverseMap K (pairActionEquiv K I c (reverseMap K (edge K i j))) := by
    apply (matrixAlgEquiv K I).injective
    ext b a
    rw [reverse_edge, reverse_entries, pairActionEquiv_edge, pairActionEquiv_edge]
    exact chowCoordinates_pullback K ℚ (Prod.map Prod.swap Prod.swap) c ((i,j),(a,b))
  rw [expand_edges K x]
  simp only [map_sum, map_smul, h]

theorem pairExchange_fixed_iff (c : EndAlgebra K (I × I)) :
    pairExchange K c = c ↔
      ∀ x : EndAlgebra K I, action K c (reverseMap K x) = reverseMap K (action K c x) := by
  simp only [← pairActionEquiv_apply]
  constructor
  · intro h x
    have he := pairActionEquiv_exchange K c (reverseMap K x)
    rw [h, reverse_reverse] at he
    exact he
  · intro h
    apply (pairActionEquiv K I).injective
    apply LinearMap.ext
    intro x
    rw [pairActionEquiv_exchange, h, reverse_reverse]

/-- The signed correspondence is invariant under actual flat pullback
by simultaneous factor exchange, with no stability assumption on U. -/
theorem pairExchange_signedCorrespondence :
    pairExchange K (signedCorrespondence K U) = signedCorrespondence K U := by
  apply (pairExchange_fixed_iff K _).mpr
  intro x
  rw [action_signedCorrespondence, action_signedCorrespondence, signedProjection_reverseMap]

end HodgeConjecture.SplitResidualProbes
