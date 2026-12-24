module

public import HodgeConjecture.Realization.Betti.QuadricResidualPairs
public import HodgeConjecture.Realization.Chow.Examples.SplitTranspose

/-!
# Sheet exchange on the two-label quadric correspondence space

The deck swap acts on both labels of a pair by flat pullback. It is
conjugation by the graph of the swap under convolution. It agrees with
reversal on the residual plane, while it exchanges the two diagonal
points. We fix the order (false,true) for the signed probes.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricSheetExchange

open SplitZeroCycles SplitChowCorrespondence QuadricCollision QuadricResidualPairs
open SplitResidualProbes (edge edge_entries quadratic quadratic_eq cubic cubic_eq)

theorem range_residual_eq :
    LinearMap.range residual = SplitResidualProbes.residual ℂ Bool := by
  ext x
  rw [mem_range_residual_iff, SplitResidualProbes.mem_residual_iff]

theorem reversePair_eq_reverseMap :
    reversePair = SplitChowTranspose.reverseMap ℂ (I := Bool) := rfl

/-- Pull back along simultaneous relabeling by the nonidentity sheet permutation. -/
def exchange : Module.End ℚ Pairs :=
  chowPullback ℂ ℚ (Prod.map Bool.not Bool.not)

theorem exchange_entries (x : Pairs) (i j : Bool) :
    matrixAlgEquiv ℂ Bool (exchange x) j i = matrixAlgEquiv ℂ Bool x (!j) (!i) :=
  chowCoordinates_pullback ℂ ℚ (Prod.map Bool.not Bool.not) x (i,j)

theorem exchange_convolution (x : Pairs) : exchange x = off * x * off := by
  apply (matrixAlgEquiv ℂ Bool).injective
  rw [map_mul, map_mul]
  ext j i
  rw [exchange_entries]
  cases i <;> cases j <;> simp [Matrix.mul_apply, off_entries, -matrixAlgEquiv_apply]

theorem exchange_involutive : Function.Involutive exchange := by
  intro x
  rw [exchange_convolution, exchange_convolution, ← mul_assoc, ← mul_assoc, off_square,
    one_mul, mul_assoc, off_square, mul_one]

theorem exchange_residual (x : Pairs) :
    residual (exchange x) = reversePair (residual x) := by
  apply (matrixAlgEquiv ℂ Bool).injective
  ext j i
  rw [residual_entries, exchange_entries, reversePair_entries, residual_entries]
  cases i <;> cases j <;> simp only [Bool.not_true, Bool.not_false, Bool.true_eq_false,
    Bool.false_eq_true, ite_true, ite_false]

theorem exchange_eq_reversePair {x : Pairs} (hx : x ∈ LinearMap.range residual) :
    exchange x = reversePair x := by
  apply (matrixAlgEquiv ℂ Bool).injective
  ext j i
  rw [exchange_entries, reversePair_entries]
  have h := (mem_range_residual_iff x).mp hx
  cases i <;> cases j <;> first | rfl | exact (h _).trans (h _).symm

theorem exchange_ne_reversePair : exchange ≠ reversePair := by
  intro h
  have e := exchange_entries (edge ℂ false false) false false
  rw [h, reversePair_entries, edge_entries, edge_entries] at e
  simp at e

theorem off_eq_edges : off = edge ℂ false true + edge ℂ true false := by
  apply (matrixAlgEquiv ℂ Bool).injective
  ext j i
  rw [off_entries, map_add, Matrix.add_apply, edge_entries, edge_entries]
  cases i <;> cases j <;> simp

theorem quadratic_eq_neg_off : quadratic ℂ false true = -off := by
  rw [quadratic_eq ℂ (by decide : false ≠ true), off_eq_edges]

theorem cubic_eq_neg_alt : cubic ℂ false true = -alt := by
  rw [cubic_eq ℂ (by decide : false ≠ true), alt, neg_sub]
  rfl

end HodgeConjecture.QuadricSheetExchange
