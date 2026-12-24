module

public import HodgeConjecture.Realization.Chow.Examples.SplitResidualProbes
public import HodgeConjecture.Realization.Chow.Examples.SplitChowDiagonal
public import Mathlib.Algebra.Ring.Commute
import Mathlib.LinearAlgebra.Projection

/-!
# The residual projector from Chow convolution

On a finite split scheme, projection onto the diagonal of the pair scheme
is restriction followed by extension by zero. It is also the sum of the
diagonal corners for convolution. Thus commutators with the individual
point projectors detect, and double commutators recover, the entire
off-diagonal part. All formulas include the empty sheet set.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.SplitResidualProbes

open SplitZeroCycles SplitChowCorrespondence SplitChowDiagonal

universe u

variable (K : Type u) [Field K] (I : Type u) [Fintype I] [DecidableEq I]

/-- Proper pushforward along the split diagonal. -/
def extendDiagonal : Chow K I ℚ →ₗ[ℚ] EndAlgebra K I :=
  chowPushforward K ℚ (fun i : I ↦ (i,i))

/-- Restrict to the diagonal and extend by zero. -/
def diagonalProjection : Module.End ℚ (EndAlgebra K I) :=
  (extendDiagonal K I).comp (restrictDiagonal K I)

/-- Keep the unequal ordered pairs. -/
def residualProjection : Module.End ℚ (EndAlgebra K I) :=
  1 - diagonalProjection K I

variable {I}

theorem extendDiagonal_eq (z : Chow K I ℚ) :
    extendDiagonal K I z = diagonalLinear K I (chowCoordinates K I ℚ z) := by
  change extendDiagonal K I z = extendDiagonal K I
    (classMap K I ℚ (cyclesOfFunction K I (chowCoordinates K I ℚ z)))
  congr 1
  apply (chowCoordinates K I ℚ).injective
  ext i
  rw [chowCoordinates_classMap, coordinates_cyclesOfFunction]

theorem restrict_extend (z : Chow K I ℚ) :
    restrictDiagonal K I (extendDiagonal K I z) = z := by
  apply (chowCoordinates K I ℚ).injective
  ext i
  refine (chowCoordinates_pullback K ℚ (fun k : I ↦ (k,k)) (extendDiagonal K I z) i).trans ?_
  change matrixAlgEquiv K I (extendDiagonal K I z) i i = _
  rw [extendDiagonal_eq, matrix_diagonalLinear, Matrix.diagonal_apply_eq]

theorem diagonalProjection_entries (x : EndAlgebra K I) (i j : I) :
    matrixAlgEquiv K I (diagonalProjection K I x) j i =
      if j = i then matrixAlgEquiv K I x j i else 0 := by
  rw [diagonalProjection, LinearMap.comp_apply, extendDiagonal_eq,
    matrix_diagonalLinear, Matrix.diagonal_apply]
  split
  · subst j
    exact chowCoordinates_pullback K ℚ (fun k : I ↦ (k,k)) x i
  · rfl

/-- Local intersection with the diagonal agrees with the geometric projection. -/
theorem diagonalProjection_eq_meet (x : EndAlgebra K I) :
    diagonalProjection K I x = meet K 1 x := by
  apply (matrixAlgEquiv K I).injective
  ext j i
  rw [diagonalProjection_entries, meet_entries, map_one, Matrix.one_apply]
  split <;> simp

theorem residualProjection_entries (x : EndAlgebra K I) (i j : I) :
    matrixAlgEquiv K I (residualProjection K I x) j i =
      if j = i then 0 else matrixAlgEquiv K I x j i := by
  change matrixAlgEquiv K I (x - diagonalProjection K I x) j i = _
  rw [map_sub, Matrix.sub_apply, diagonalProjection_entries]
  split <;> simp

variable (I)

theorem diagonalProjection_idempotent : IsIdempotentElem (diagonalProjection K I) := by
  apply LinearMap.ext
  intro x
  change extendDiagonal K I (restrictDiagonal K I (extendDiagonal K I _)) = _
  rw [restrict_extend]
  rfl

theorem residualProjection_idempotent : IsIdempotentElem (residualProjection K I) :=
  (diagonalProjection_idempotent K I).one_sub

theorem projections_complementary :
    diagonalProjection K I + residualProjection K I = 1 ∧
    diagonalProjection K I * residualProjection K I = 0 ∧
    residualProjection K I * diagonalProjection K I = 0 :=
  ⟨add_sub_cancel _ _, (diagonalProjection_idempotent K I).mul_one_sub_self,
    (diagonalProjection_idempotent K I).one_sub_mul_self⟩

theorem range_residualProjection : LinearMap.range (residualProjection K I) = residual K I := by
  rw [residualProjection,
    ← LinearMap.IsIdempotentElem.ker_eq_range_one_sub (diagonalProjection_idempotent K I)]
  exact LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr
    (Function.LeftInverse.injective (restrict_extend K (I := I))))

variable {I}

/-- Extract the coefficient at the ordered pair with input i and output j. -/
theorem corner (x : EndAlgebra K I) (i j : I) :
    edge K j j * x * edge K i i = matrixAlgEquiv K I x j i • edge K i j := by
  apply (matrixAlgEquiv K I).injective
  simp only [map_mul, map_smul, edge, matrixAlgEquiv_apply,
    matrixCoordinates_pointCorrespondence, Matrix.single_mul_mul_single,
    Matrix.smul_single, one_mul, mul_one, smul_eq_mul]

theorem point_idempotent (i : I) : IsIdempotentElem (edge K i i) := by
  apply (matrixAlgEquiv K I).injective
  simp only [map_mul, edge, matrixAlgEquiv_apply, matrixCoordinates_pointCorrespondence,
    Matrix.single_mul_single_same, one_mul]

theorem sum_points : ∑ i : I, edge K i i = 1 := by
  apply (matrixAlgEquiv K I).injective
  ext j i
  rw [map_sum, map_one, Matrix.sum_apply, Matrix.one_apply]
  simp only [edge_entries, ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [eq_comm]

theorem sum_corners (x : EndAlgebra K I) :
    ∑ i, edge K i i * x * edge K i i = diagonalProjection K I x := by
  apply (matrixAlgEquiv K I).injective
  ext j i
  rw [diagonalProjection_entries, map_sum, Matrix.sum_apply]
  simp only [corner, map_smul, Matrix.smul_apply, smul_eq_mul, edge_entries, mul_ite,
    mul_one, mul_zero, ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : j = i <;> simp [h, Ne.symm]

/-- An intrinsic convolution formula for the off-diagonal projection. -/
theorem sum_double_commutator (x : EndAlgebra K I) :
    ∑ i, ⁅⁅x, edge K i i⁆, edge K i i⁆ = (2 : ℚ) • residualProjection K I x := by
  have step (i : I) :
      ⁅⁅x, edge K i i⁆, edge K i i⁆ =
        x * edge K i i + edge K i i * x - (2 : ℚ) • (edge K i i * x * edge K i i) := by
    have h : edge K i i * edge K i i = edge K i i := point_idempotent K i
    rw [Ring.lie_def, Ring.lie_def, sub_mul, mul_sub, mul_assoc x,
      ← mul_assoc _ _ x, h, ← mul_assoc, two_smul]
    abel
  simp only [step, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, sum_points, one_mul, mul_one, ← Finset.smul_sum, sum_corners]
  change _ = (2 : ℚ) • (x - diagonalProjection K I x)
  simp only [smul_sub, two_smul]

/-- The joint centralizer of all point projectors is precisely the diagonal. -/
theorem residualProjection_zero_iff (x : EndAlgebra K I) :
    residualProjection K I x = 0 ↔ ∀ i, Commute x (edge K i i) := by
  constructor
  · intro h i
    have hx : x = diagonalProjection K I x := sub_eq_zero.mp h
    rw [hx, diagonalProjection, LinearMap.comp_apply, extendDiagonal_eq]
    let f := chowCoordinates K I ℚ (restrictDiagonal K I x)
    have hm := (Commute.all f (Pi.single i 1)).map (diagonalAlgHom K I)
    rw [diagonalAlgHom_single] at hm
    exact hm
  · intro h
    have he := (sum_double_commutator K x).symm
    simp only [fun i ↦ (h i).lie_eq] at he
    simp only [Ring.lie_def, zero_mul, mul_zero, sub_zero, Finset.sum_const_zero] at he
    exact (smul_eq_zero.mp he).resolve_left (by decide)

/-- First commutators separate all residual classes, without any sheet choice. -/
theorem residualProjection_eq_iff (x y : EndAlgebra K I) :
    residualProjection K I x = residualProjection K I y ↔
      ∀ i : I, ⁅x, edge K i i⁆ = ⁅y, edge K i i⁆ := by
  rw [← sub_eq_zero, ← map_sub, residualProjection_zero_iff]
  apply forall_congr'
  intro i
  rw [← sub_eq_zero, commute_iff_lie_eq]
  simp only [Ring.lie_def, sub_mul, mul_sub]
  abel_nf

/-- Local intersection by a sheet difference is convolution commutation
with the corresponding point projector, in the input-minus-output order. -/
theorem commutator_eq_meet (x : EndAlgebra K I) (i : I) :
    ⁅x, edge K i i⁆ = meet K x (probe K i) := by
  apply (matrixAlgEquiv K I).injective
  ext t s
  rw [Ring.lie_def, map_sub, Matrix.sub_apply, map_mul, map_mul, meet_entries, probe_entries]
  simp only [edge, matrixAlgEquiv_apply, matrixCoordinates_pointCorrespondence]
  by_cases hs : s = i
  · subst s
    by_cases ht : t = i
    · subst t
      simp
    · simp [ht, Ne.symm ht]
  · by_cases ht : t = i
    · subst t
      simp [hs, Ne.symm hs]
    · simp [hs, Ne.symm hs, ht, Ne.symm ht]

/-- Each unequal pair contributes once for each of its two endpoints. -/
theorem sum_double_meet (x : EndAlgebra K I) :
    ∑ i, meet K (meet K x (probe K i)) (probe K i) =
      (2 : ℚ) • residualProjection K I x := by
  simpa only [commutator_eq_meet] using sum_double_commutator K x

/-- The sheet differences acting by intersection separate the full residual.
Their linear span as individual classes can be strictly smaller. -/
theorem residual_ext_iff {x y : EndAlgebra K I} (hx : x ∈ residual K I) (hy : y ∈ residual K I) :
    x = y ↔ ∀ i, meet K x (probe K i) = meet K y (probe K i) := by
  have fixed (w : EndAlgebra K I) (hw : w ∈ residual K I) : residualProjection K I w = w := by
    rw [← range_residualProjection] at hw
    exact (LinearMap.IsIdempotentElem.mem_range_iff (residualProjection_idempotent K I)).mp hw
  simpa only [fixed x hx, fixed y hy, commutator_eq_meet] using
    residualProjection_eq_iff K x y

end HodgeConjecture.SplitResidualProbes

end
