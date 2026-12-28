module

public import HodgeConjecture.Realization.Chow.ToricSignedCorrespondence
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Signed readings from toric flips and reversal

Two flip differences isolate the unordered pair. Subtracting or adding
its transpose then gives eight times the corresponding signed component.
Consequently a nonzero reading on a stable subspace forces membership of
the whole signed line, without any assumption on an ambient realization.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.SplitResidualProbes

open SplitChowCorrespondence SplitChowTranspose SplitDiagonalAction

universe u

variable (K : Type u) [Field K] {I : Type u} [Fintype I] [DecidableEq I]

/-- The orientation agrees with the cubic, which is the reverse edge
minus the forward edge. -/
def pairReading (i j : I) : EndAlgebra K I →ₗ[ℚ] ℚ :=
  (2 : ℚ)⁻¹ • ((Matrix.entryLinearMap ℚ ℚ i j - Matrix.entryLinearMap ℚ ℚ j i).comp
    (matrixAlgEquiv K I).toLinearEquiv.toLinearMap)

/-- The minus sign agrees with the quadratic, the negative edge sum. -/
def symmetricReading (i j : I) : EndAlgebra K I →ₗ[ℚ] ℚ :=
  (2 : ℚ)⁻¹ • ((-(Matrix.entryLinearMap ℚ ℚ i j + Matrix.entryLinearMap ℚ ℚ j i)).comp
    (matrixAlgEquiv K I).toLinearEquiv.toLinearMap)

theorem pairReading_apply (i j : I) (x : EndAlgebra K I) :
    pairReading K i j x = (matrixAlgEquiv K I x i j - matrixAlgEquiv K I x j i) / 2 := by
  rw [div_eq_mul_inv, mul_comm]
  rfl

theorem symmetricReading_apply (i j : I) (x : EndAlgebra K I) :
    symmetricReading K i j x = -(matrixAlgEquiv K I x i j + matrixAlgEquiv K I x j i) / 2 := by
  rw [div_eq_mul_inv, mul_comm]
  rfl

theorem pairReading_diagonal (i : I) (x : EndAlgebra K I) : pairReading K i i x = 0 := by
  rw [pairReading_apply, sub_self, zero_div]

theorem pairReading_reverse (i j : I) (x : EndAlgebra K I) :
    pairReading K i j (reverseMap K x) = -pairReading K i j x := by
  rw [pairReading_apply, reverse_entries, reverse_entries, pairReading_apply, ← neg_div, neg_sub]

theorem symmetricReading_reverse (i j : I) (x : EndAlgebra K I) :
    symmetricReading K i j (reverseMap K x) = symmetricReading K i j x := by
  rw [symmetricReading_apply, reverse_entries, reverse_entries, symmetricReading_apply, add_comm]

theorem pairReading_cubic {i j : I} (hij : i ≠ j) : pairReading K i j (cubic K i j) = 1 := by
  rw [pairReading_apply, cubic_eq K hij, map_sub]
  norm_num [Matrix.sub_apply, edge_entries, hij, hij.symm, -matrixAlgEquiv_apply]

theorem symmetricReading_quadratic {i j : I} (hij : i ≠ j) :
    symmetricReading K i j (quadratic K i j) = 1 := by
  rw [symmetricReading_apply, quadratic_eq K hij, map_neg, map_add]
  norm_num [Matrix.neg_apply, Matrix.add_apply, edge_entries, hij, hij.symm, -matrixAlgEquiv_apply]

theorem pairReading_quadratic (i j : I) {a b : I} (hab : a ≠ b) :
    pairReading K i j (quadratic K a b) = 0 := by
  have h := pairReading_reverse K i j (quadratic K a b)
  rw [reverse_quadratic K hab] at h
  exact neg_eq_self.mp h.symm

theorem symmetricReading_cubic (i j : I) {a b : I} (hab : a ≠ b) :
    symmetricReading K i j (cubic K a b) = 0 := by
  have h := symmetricReading_reverse K i j (cubic K a b)
  rw [reverse_cubic K hab, map_neg] at h
  exact neg_eq_self.mp h

/-- The alternating readings detect departure from the fixed space. -/
theorem pairReading_zero_iff (x : EndAlgebra K I) :
    (∀ i j : I, i ≠ j → pairReading K i j x = 0) ↔ reverseMap K x = x := by
  constructor
  · intro h
    apply (matrixAlgEquiv K I).injective
    ext i j
    rw [reverse_entries]
    by_cases hji : j = i
    · rw [hji]
    have he := h j i hji
    rw [pairReading_apply, div_eq_zero_iff, or_iff_left (by norm_num : (2 : ℚ) ≠ 0),
      sub_eq_zero] at he
    exact he
  · intro h i j _
    have he := pairReading_reverse K i j x
    rw [h] at he
    exact neg_eq_self.mp he.symm

/-- Off-diagonal symmetric readings detect the other sign on the residual. -/
theorem symmetricReading_zero_iff {x : EndAlgebra K I} (hx : x ∈ residual K I) :
    (∀ i j : I, i ≠ j → symmetricReading K i j x = 0) ↔ reverseMap K x = -x := by
  constructor
  · intro h
    apply (matrixAlgEquiv K I).injective
    ext i j
    rw [reverse_entries, map_neg, Matrix.neg_apply]
    by_cases hji : j = i
    · rw [hji, (mem_residual_iff K x).mp hx, neg_zero]
    have he := h j i hji
    rw [symmetricReading_apply, div_eq_zero_iff, or_iff_left (by norm_num : (2 : ℚ) ≠ 0),
      neg_eq_zero] at he
    exact eq_neg_of_add_eq_zero_left he
  · intro h i j _
    have he := symmetricReading_reverse K i j x
    rw [h, map_neg] at he
    exact neg_eq_self.mp he

def flipDifference (i : I) : Module.End ℚ (EndAlgebra K I) :=
  1 - (conjugate K (SplitDiagonalAction.flip i)).toLinearEquiv.toLinearMap

theorem flipDifference_apply (i : I) (x : EndAlgebra K I) :
    flipDifference K i x = x - conjugate K (SplitDiagonalAction.flip i) x := rfl

private theorem flipDifference_pair {i j : I} (hij : i ≠ j) (x : EndAlgebra K I) :
    flipDifference K i (flipDifference K j x) =
      (4 : ℚ) • (matrixAlgEquiv K I x j i • edge K i j +
        matrixAlgEquiv K I x i j • edge K j i) :=
  double_difference K x hij

theorem extract_cubic {i j : I} (hij : i ≠ j) (x : EndAlgebra K I) :
    flipDifference K i (flipDifference K j x) -
      reverseMap K (flipDifference K i (flipDifference K j x)) =
      (8 : ℚ) • (pairReading K i j x • cubic K i j) := by
  rw [flipDifference_pair K hij, map_smul, map_add, map_smul, map_smul, reverse_edge,
    reverse_edge, pairReading_apply, cubic_eq K hij]
  module

theorem extract_quadratic {i j : I} (hij : i ≠ j) (x : EndAlgebra K I) :
    flipDifference K i (flipDifference K j x) +
      reverseMap K (flipDifference K i (flipDifference K j x)) =
      (8 : ℚ) • (symmetricReading K i j x • quadratic K i j) := by
  rw [flipDifference_pair K hij, map_smul, map_add, map_smul, map_smul, reverse_edge,
    reverse_edge, symmetricReading_apply, quadratic_eq K hij]
  module

variable {U : Submodule ℚ (EndAlgebra K I)} (hs : Stable K U)
  {x : EndAlgebra K I} (hx : x ∈ U)

include hs hx

theorem flipDifference_mem (t : I) : flipDifference K t x ∈ U :=
  U.sub_mem hx (hs.1 t x hx)

theorem cubic_mem_of_pairReading {i j : I} (hij : i ≠ j) (hn : pairReading K i j x ≠ 0) :
    cubic K i j ∈ U := by
  have hy := flipDifference_mem K hs (flipDifference_mem K hs hx j) i
  have h := U.sub_mem hy (hs.2 _ hy)
  rw [extract_cubic K hij, U.smul_mem_iff (by norm_num : (8 : ℚ) ≠ 0), U.smul_mem_iff hn] at h
  exact h

theorem quadratic_mem_of_symmetricReading {i j : I} (hij : i ≠ j)
    (hn : symmetricReading K i j x ≠ 0) : quadratic K i j ∈ U := by
  have hy := flipDifference_mem K hs (flipDifference_mem K hs hx j) i
  have h := U.add_mem hy (hs.2 _ hy)
  rw [extract_quadratic K hij, U.smul_mem_iff (by norm_num : (8 : ℚ) ≠ 0), U.smul_mem_iff hn] at h
  exact h

end HodgeConjecture.SplitResidualProbes
