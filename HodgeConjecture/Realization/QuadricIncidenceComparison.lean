module

public import HodgeConjecture.Realization.Chow.ToricIncidenceFlip
public import HodgeConjecture.Realization.Betti.QuadricRetraction
public import HodgeConjecture.Realization.ToricGeometricStability
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two symmetric readings with different endpoint signs

For three distinct labels choose the symmetric readings at ij and jk
as the two ruling coordinates. The resulting comparison is deliberately
different from the two-label comparison. Reversal acts trivially here.
The retraction provides the missing non-scalar flip on the entire image.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricIncidenceComparison

open SchemeCycles ProjectiveLineProductBetti ProjectiveLineProductSpanning
open ProjectiveLineProductChow ProjectiveLineProductChowFiberRealization
open SplitChowCorrespondence SplitResidualProbes SplitChowTranspose
open ToricTransport QuadricRetraction QuadricRulingPush

local notation "q" => rationalClassMap (dimensionFunction ℂ) 1
local notation "Ops" => CycleOperators.actions q ordinaryChowCycleClass

/-- Two independent weights, using only the identity and retraction. -/
def weights (a b : ℚ) : Ops := b • (1 : Ops) + (a - b) • projector

theorem weights_apply (a b : ℚ) (z : ProductH2) :
    (weights a b).val.2.2 z = b • z + (a - b) • betti z := rfl

theorem weights_first (a b : ℚ) :
    (weights a b).val.2.2 firstClass = a • firstClass := by
  rw [weights_apply, betti_first, ← add_smul, add_sub_cancel]

theorem weights_second (a b : ℚ) :
    (weights a b).val.2.2 secondClass = b • secondClass := by
  rw [weights_apply, betti_second, smul_zero, add_zero]

theorem weights_flip : weights (-1) 1 = QuadricRetraction.flip := by
  rw [weights, one_smul, show (-1 : ℚ) - 1 = -2 by norm_num]
  rfl

theorem weights_mul (a b c d : ℚ) :
    weights a b * weights c d = weights (a * c) (b * d) := by
  have hp : projector * projector = projector := projector_idempotent
  simp only [weights, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, hp, smul_add, smul_smul]
  rw [add_assoc, ← add_smul, ← add_smul, mul_comm d b,
    show d * (a - b) + ((c - d) * b + (c - d) * (a - b)) = a * c - b * d by ring]

theorem weights_one : weights 1 1 = 1 := by
  rw [weights, one_smul, sub_self, zero_smul, add_zero]

variable {I : Type} [Fintype I] [DecidableEq I] (i j k : I)

def comparison : EndAlgebra ℂ I →ₗ[ℚ] ProductH2 :=
  (symmetricReading ℂ i j).smulRight firstClass +
    (symmetricReading ℂ j k).smulRight secondClass

theorem comparison_apply (x : EndAlgebra ℂ I) :
    comparison i j k x = symmetricReading ℂ i j x • firstClass +
      symmetricReading ℂ j k x • secondClass := rfl

theorem representative (x : EndAlgebra ℂ I) :
    ordinaryChowCycleClass (q (cycleSection
      (symmetricReading ℂ i j x, symmetricReading ℂ j k x))) = comparison i j k x := by
  rw [class_cycleSection, ordinaryChowCycleClass, fiberBettiRealization_section]
  rfl

theorem reversal (x : EndAlgebra ℂ I) :
    comparison i j k (reverseMap ℂ x) = comparison i j k x := by
  rw [comparison_apply, symmetricReading_reverse, symmetricReading_reverse, comparison_apply]

omit [Fintype I] in
def weight (t : I) : ℚ := if i = t ∨ j = t then -1 else 1

def operators (t : I) : Ops := weights (weight i j t) (weight j k t)

omit [Fintype I] in
theorem operators_sq (t : I) : operators i j k t ^ 2 = 1 := by
  have hs (s u : I) : weight s u t * weight s u t = 1 := by
    unfold weight
    split <;> norm_num
  rw [operators, pow_two, weights_mul, hs, hs, weights_one]

omit [Fintype I] in
theorem operators_commute (t u : I) :
    operators i j k t * operators i j k u = operators i j k u * operators i j k t := by
  rw [operators, operators, weights_mul, weights_mul, mul_comm (weight i j t),
    mul_comm (weight j k t)]

theorem reading_flip (hij : i ≠ j) (t : I) (x : EndAlgebra ℂ I) :
    symmetricReading ℂ i j (flipMap ℂ t x) = weight i j t * symmetricReading ℂ i j x := by
  change symmetricReading ℂ i j (SplitDiagonalAction.conjugate ℂ
    (SplitDiagonalAction.flip t) x) = _
  rw [symmetricReading_apply, symmetricReading_apply, SplitDiagonalAction.conjugate_entries,
    SplitDiagonalAction.conjugate_entries]
  by_cases hi : i = t
  · subst t
    norm_num [weight, SplitDiagonalAction.flip, hij.symm]
    ring
  by_cases hj : j = t
  · subst t
    norm_num [weight, SplitDiagonalAction.flip, hij]
    ring
  norm_num [weight, SplitDiagonalAction.flip, hi, hj]

variable {i j k} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)

include hij hjk

theorem intertwines (t : I) (x : EndAlgebra ℂ I) :
    (operators i j k t).val.2.2 (comparison i j k x) = comparison i j k (flipMap ℂ t x) := by
  rw [operators, comparison_apply, map_add, map_smul, map_smul, weights_first, weights_second,
    comparison_apply, reading_flip i j hij, reading_flip j k hjk]
  module

theorem onProbes (U : Submodule ℚ (EndAlgebra ℂ I)) :
    OnProbes ℂ U (comparison i j k) (operators i j k) 1 :=
  fun x _ _ ↦ ⟨fun t ↦ intertwines hij hjk t x, (reversal i j k x).symm⟩

theorem chow_flip (t : I) (z : RationalChowGroup (dimensionFunction ℂ) 1) (x : EndAlgebra ℂ I)
    (hz : ordinaryChowCycleClass z = comparison i j k x) :
    ordinaryChowCycleClass ((operators i j k t).val.2.1 z) =
      comparison i j k (action ℂ (flipCorrespondence ℂ t) x) := by
  rw [CycleOperators.realize_apply, hz, action_flipCorrespondence, intertwines hij hjk]

include hki

omit [Fintype I] hjk in
theorem at_first : operators i j k i = QuadricRetraction.flip := by
  rw [operators, weight, weight, ite_eq_left (.inl rfl),
    ite_eq_right (not_or.mpr ⟨hij.symm,hki⟩), weights_flip]

theorem images :
    comparison i j k (quadratic ℂ i j) = firstClass ∧
    comparison i j k (quadratic ℂ j k) = secondClass := by
  constructor
  · rw [comparison_apply, symmetricReading_quadratic ℂ hij, symmetricReading_apply,
      quadratic_eq ℂ hij, map_neg, map_add]
    norm_num [Matrix.neg_apply, Matrix.add_apply, edge_entries, hij, hij.symm, hjk,
      hjk.symm, hki, hki.symm, -matrixAlgEquiv_apply]
  · rw [comparison_apply, symmetricReading_quadratic ℂ hjk, symmetricReading_apply,
      quadratic_eq ℂ hjk, map_neg, map_add]
    norm_num [Matrix.neg_apply, Matrix.add_apply, edge_entries, hij, hij.symm, hjk,
      hjk.symm, hki, hki.symm, -matrixAlgEquiv_apply]

theorem covers : (residual ℂ I).map (comparison i j k) = ⊤ := by
  apply eq_top_iff.mpr
  intro z _
  obtain ⟨a,b,rfl⟩ := classes_span z
  refine ⟨a • quadratic ℂ i j + b • quadratic ℂ j k, ?_, ?_⟩
  · exact Submodule.add_mem _ (Submodule.smul_mem _ _
      (meet_mem_residual ℂ (probe_mem_residual ℂ i) _))
      (Submodule.smul_mem _ _ (meet_mem_residual ℂ (probe_mem_residual ℂ j) _))
  · rw [map_add, map_smul, map_smul, (images hij hjk hki).1, (images hij hjk hki).2]

theorem beyond_reversal :
    ¬ ∃ a b : ℚ, ∀ x ∈ residual ℂ I, comparison i j k (flipMap ℂ i x) =
      a • comparison i j k x + b • comparison i j k (reverseMap ℂ x) := by
  apply flip_not_in_exchange_span ℂ _ _ hij hjk hki
    (meet_mem_residual ℂ (probe_mem_residual ℂ i) _)
    (meet_mem_residual ℂ (probe_mem_residual ℂ j) _)
  · rw [(images hij hjk hki).1]
    intro hz
    exact lineGenerator_ne_zero (by rw [← firstProbe_firstClass, hz, map_zero])
  · rw [(images hij hjk hki).2]
    intro hz
    exact lineGenerator_ne_zero (by rw [← secondProbe_secondClass, hz, map_zero])

end HodgeConjecture.QuadricIncidenceComparison
