module

public import GaloisResidual.Flip
public import GaloisResidual.OffDiagonal
public import GaloisObstructionTheory.Hodge.Collision.ProjectorReadout
public import HodgeConjecture.Realization.Betti.QuadricResidualProbe
public import HodgeConjecture.Realization.Betti.QuadricResidualPairs

/-!
# The two graph tests through the intrinsic collision

The rational split correspondence has two real-valued weights. Their
difference needs an imaginary factor to give equivariant values on the
two unequal embeddings. This comparison respects addition and reversal.
The multiplication laws differ, already on the alternating generator.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace HodgeConjecture.GaloisResidual

open CategoryTheory ProjectiveLineProductBetti ProjectiveLineProductGraph
open ProjectiveLineConjugation (pointMap)
open QuadricResidualProbe QuadricComparison QuadricCollision
open QuadricResidualPairs (alt weights reversePair)
open ProjectiveLineProductChowFiberRealization InvolutionSplitting
open CollisionIdeals

local notation "P" => QuadricResidualPairs.residual

theorem complex_off_iff (x : Tensor) :
    x ∈ offSupport ℝ ℂ ↔ x ∈ residual := by
  rw [mem_offSupport, mem_residual_iff]
  rfl

theorem r_mul_e : r * e = 0 := by
  apply tensor_ext
  intro i j
  rw [map_mul, map_zero, eval_r, eval_e]
  split <;> simp

theorem flip_e : flip e = e := by
  apply tensor_ext
  intro i j
  rw [eval_flip, eval_e, eval_e]
  cases i <;> cases j <;> rfl

/-- Evaluate on the two graphs, before imposing any spanning hypothesis. -/
def graphValue (z : ProductH2) : Tensor :=
  (test (𝟙 Line) z : ℝ) • e + (test pointMap z : ℝ) • a

theorem graph_add (z w : ProductH2) : graphValue (z + w) = graphValue z + graphValue w := by
  simp only [graphValue, map_add, Rat.cast_add, add_smul]
  exact add_add_add_comm _ _ _ _

theorem graph_flip (z : ProductH2) : flip (graphValue z) = graphValue (swap z) := by
  rw [graphValue, graphValue, diagonal_swap, conjugation_swap, map_add, map_smul,
    map_smul, flip_e, flip_a, Rat.cast_neg, neg_smul, smul_neg]

theorem graph_probe (z : ProductH2) :
    (probe (graphValue z)).re = 0 ∧ (probe (graphValue z)).im = test pointMap z := by
  rw [graphValue, probe, map_add, map_smul, map_smul, eval_e, eval_a]
  simp

theorem graph_residual (z : ProductH2) :
    r * graphValue z = graphValue (sign swap z) := by
  rw [graphValue, graphValue, diagonal_sign, conjugation_sign, Rat.cast_zero, zero_smul,
    zero_add, mul_add, mul_smul_comm, mul_smul_comm, r_mul_e, r_mul_a, smul_zero, zero_add]

theorem graph_alternating (z : ProductH2) :
    r * graphValue z = (test pointMap z : ℝ) • a := by
  rw [graph_residual, graphValue, diagonal_sign, conjugation_sign, Rat.cast_zero, zero_smul, zero_add]

/-- The two sheet readings determine equality on the sign part. -/
theorem residual_eq_iff (z w : ProductH2) :
    r * graphValue z = r * graphValue w ↔ sign swap z = sign swap w := by
  rw [← probe_iff]
  constructor
  · intro h
    have e := congrArg (fun x ↦ (probe x).im) h
    rw [graph_residual, graph_residual, (graph_probe _).2, (graph_probe _).2,
      conjugation_sign, conjugation_sign] at e
    exact_mod_cast e
  · intro h
    rw [graph_alternating, graph_alternating, h]

theorem residual_chow (z : ProductH2) (q : ℚ) (hq : (probe (graphValue z)).im = q) :
    ordinaryChowCycleClass ((-q / 2) • signedRulings) = sign swap z := by
  rw [(graph_probe _).2] at hq
  have h : test pointMap z = q := by exact_mod_cast hq
  rw [← h, QuadricResidualProbe.chow]

/-- On the full off-diagonal space use both weights, even away from the graph image. -/
def pairValue (x : Pairs) : Tensor :=
  ((weights x).1 : ℝ) • r + ((weights x).2 : ℝ) • a

theorem pair_probe (x : Pairs) :
    (probe (pairValue x)).re = (weights x).1 ∧ (probe (pairValue x)).im = (weights x).2 := by
  rw [pairValue, probe, map_add, map_smul, map_smul, eval_r, eval_a]
  simp

theorem pair_off : pairValue off = r := by
  simp [pairValue, QuadricResidualPairs.weights_off]

theorem pair_alt : pairValue alt = a := by
  simp [pairValue, QuadricResidualPairs.weights_alt]

theorem pair_residual (x : Pairs) : pairValue (P x) = pairValue x := by
  rw [pairValue, QuadricResidualPairs.weights_residual, pairValue]

theorem pair_mem (x : Pairs) : pairValue x ∈ offSupport ℝ ℂ := by
  rw [complex_off_iff, mem_residual_iff, pairValue, mul_add, mul_smul_comm, mul_smul_comm,
    r_mul_r, r_mul_a]

theorem pair_eq_iff (x y : Pairs) : pairValue x = pairValue y ↔ P x = P y := by
  constructor
  · intro h
    have hr := (pair_probe x).1
    have hi := (pair_probe x).2
    rw [h, (pair_probe y).1] at hr
    rw [h, (pair_probe y).2] at hi
    have hw : weights y = weights x := Prod.ext (by exact_mod_cast hr) (by exact_mod_cast hi)
    rw [QuadricResidualPairs.residual_decomposition, QuadricResidualPairs.residual_decomposition y, hw]
  · intro h
    rw [← pair_residual x, ← pair_residual y, h]

theorem pair_flip (x : Pairs) : flip (pairValue x) = pairValue (reversePair x) := by
  rw [← pair_residual (reversePair x), ← QuadricResidualPairs.reversePair_residual,
    QuadricResidualPairs.residual_decomposition, map_add, map_smul, map_smul,
    QuadricResidualPairs.reversePair_off, QuadricResidualPairs.reversePair_alt,
    smul_neg, ← neg_smul, pairValue, pairValue, QuadricResidualPairs.weights_combination,
    map_add, map_smul, map_smul, flip_r, flip_a, Rat.cast_neg, neg_smul, smul_neg]

theorem graph_pair_square (z : ProductH2) :
    pairValue (P (tests z)) = r * graphValue z := by
  rw [pair_residual, pairValue, QuadricResidualPairs.weights_tests, graph_alternating]
  simp

/-- Projector readout on the original ordered-pair space. -/
theorem excluded_iff (x y : Pairs) :
    diagonalProjector x = diagonalProjector y ↔ y - x ∈ LinearMap.range P :=
  ProjectorReadout.projector_eq_iff_sub_mem_complement diagonalProjector
    diagonalProjector_idempotent x y

theorem products_differ :
    pairValue (SplitZeroCycles.chowIntersection ℂ ℚ alt alt) ≠ pairValue alt * pairValue alt := by
  rw [QuadricResidualPairs.alt_intersection, pair_off, pair_alt, a_sq]
  intro h
  have e := congrArg (fun x ↦ (probe x).re) h
  rw [probe_r, probe, map_neg, eval_r] at e
  norm_num at e

end HodgeConjecture.GaloisResidual

end
