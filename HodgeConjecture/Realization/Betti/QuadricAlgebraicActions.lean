module

public import HodgeConjecture.Realization.Betti.QuadricPairReadings
import Mathlib.Tactic.NormNum

/-!
# Algebraic actions on the two-label quadric residual

On the residual plane both label flips act by negation. Reversal is
realized by scheme pushforward along the exchange of the two factors.
The realization squares hold for every rational cycle with the given
Betti image, including cycles outside the span of the two chosen fibers.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricAlgebraicActions

open SplitChowCorrespondence SplitResidualProbes SplitChowTranspose
open SplitDiagonalAction (conjugate conjugate_entries)
open QuadricCollision (Pairs)
open QuadricRulingRepresentatives QuadricRulingTransport QuadricRulingPush
open QuadricAlternatingLift QuadricSheetExchange ProjectiveLineProductGraph

variable {x : Pairs}

/-- Every off-diagonal pair has either label as an endpoint. -/
theorem flip_eq_neg (t : Bool) (hx : x ∈ residual ℂ Bool) :
    conjugate ℂ (SplitDiagonalAction.flip t) x = -x := by
  apply (matrixAlgEquiv ℂ Bool).injective
  ext j i
  rw [conjugate_entries, map_neg, Matrix.neg_apply]
  have hd := (mem_residual_iff ℂ x).mp hx
  cases t <;> cases i <;> cases j <;> simp [SplitDiagonalAction.flip, hd]

theorem stable_residual : Stable ℂ (residual ℂ Bool) := by
  constructor
  · intro t y hy
    rw [flip_eq_neg t hy]
    exact Submodule.neg_mem _ hy
  · exact fun _ hy ↦ reverse_mem_residual ℂ hy

theorem edge_full : FullSample ℂ (residual ℂ Bool) (edge ℂ false true) := by
  intro i j hij
  cases i <;> cases j <;> first | exact (hij rfl).elim |
    constructor <;> intro _ <;>
      norm_num [pairReading_apply, symmetricReading_apply, edge_entries, -matrixAlgEquiv_apply]

theorem betti_flip (t : Bool) (hx : x ∈ residual ℂ Bool) :
    betti (conjugate ℂ (SplitDiagonalAction.flip t) x) = -betti x := by
  rw [flip_eq_neg t hx, map_neg]

theorem cycle_flip (t : Bool) (hx : x ∈ residual ℂ Bool) :
    cycle (conjugate ℂ (SplitDiagonalAction.flip t) x) = -cycle x := by
  rw [flip_eq_neg t hx, map_neg]

theorem chow_flip (t : Bool) (hx : x ∈ residual ℂ Bool) :
    chow (conjugate ℂ (SplitDiagonalAction.flip t) x) = -chow x := by
  rw [flip_eq_neg t hx, map_neg]

private theorem reverse_eq_exchange (hx : x ∈ residual ℂ Bool) :
    reverseMap ℂ x = exchange x :=
  (exchange_eq_reversePair (range_residual_eq.ge hx)).symm

theorem betti_reverseMap (hx : x ∈ residual ℂ Bool) :
    betti (reverseMap ℂ x) = swap (betti x) := by
  rw [reverse_eq_exchange hx, betti_exchange]

theorem cycle_reverseMap (hx : x ∈ residual ℂ Bool) :
    cycle (reverseMap ℂ x) = cyclePush (cycle x) := by
  rw [reverse_eq_exchange hx, cycle_exchange]

theorem chow_reverseMap (hx : x ∈ residual ℂ Bool) :
    chow (reverseMap ℂ x) = push (chow x) := by
  rw [reverse_eq_exchange hx, chow_exchange]

theorem realize_flip (t : Bool) (hx : x ∈ residual ℂ Bool)
    {z : RulingCycles} (hz : realize z = betti x) :
    realize (-z) = betti (conjugate ℂ (SplitDiagonalAction.flip t) x) := by
  rw [map_neg, hz, betti_flip t hx]

theorem realize_reverse (hx : x ∈ residual ℂ Bool)
    {z : RulingCycles} (hz : realize z = betti x) :
    realize (cyclePush z) = betti (reverseMap ℂ x) := by
  rw [betti_reverseMap hx, ← hz, realize, LinearMap.comp_apply, class_cyclePush,
    realize_push, LinearMap.comp_apply]

theorem cycle_edges :
    cycle (edge ℂ false true) = vertical ∧
    cycle (edge ℂ true false) = cyclePush vertical := by
  have h : cycle (edge ℂ false true) = vertical := by
    rw [cycle, LinearMap.comp_apply, coefficients_apply, edge_entries, edge_entries]
    simp [vertical]
  refine ⟨h, ?_⟩
  rw [← reverse_edge, cycle_reverseMap (SplitDiagonalAction.edge_mem_residual ℂ
    (by decide : false ≠ true)), h]

theorem cycle_quadratic :
    cycle (quadratic ℂ false true) = -(vertical + cyclePush vertical) := by
  rw [quadratic_eq ℂ (by decide : false ≠ true), map_neg, map_add, cycle_edges.1, cycle_edges.2]

theorem cycle_cubic :
    cycle (cubic ℂ false true) = cyclePush vertical - vertical := by
  rw [cubic_eq ℂ (by decide : false ≠ true), map_sub, cycle_edges.1, cycle_edges.2]

end HodgeConjecture.QuadricAlgebraicActions
