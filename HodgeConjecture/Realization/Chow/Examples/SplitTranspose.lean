module

public import HodgeConjecture.Realization.Chow.Examples.SplitResidualVanishing

/-!
# Transpose on split Chow correspondences

Flat pullback along the exchange of the two factors transposes the
matrix of a correspondence and reverses convolution. The quadratic
and cubic tests for a pair have opposite transpose signs.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.SplitChowTranspose

open SplitChowCorrespondence SplitResidualProbes SplitZeroCycles

universe u

variable (K : Type u) [Field K] {I : Type u} [Fintype I] [DecidableEq I]

/-- Exchange the two factors of the split product on rational Chow classes. -/
def reverseMap : EndAlgebra K I →ₗ[ℚ] EndAlgebra K I :=
  chowPullback K ℚ (Prod.swap : I × I → I × I)

theorem reverse_entries (x : EndAlgebra K I) (i j : I) :
    matrixAlgEquiv K I (reverseMap K x) j i = matrixAlgEquiv K I x i j :=
  chowCoordinates_pullback K ℚ (Prod.swap : I × I → I × I) x (i,j)

theorem reverse_matrix (x : EndAlgebra K I) :
    matrixAlgEquiv K I (reverseMap K x) = Matrix.transpose (matrixAlgEquiv K I x) := by
  ext j i
  exact reverse_entries K x i j

theorem reverse_reverse (x : EndAlgebra K I) : reverseMap K (reverseMap K x) = x := by
  apply (matrixAlgEquiv K I).injective
  rw [reverse_matrix, reverse_matrix, Matrix.transpose_transpose]

theorem reverse_mul (x y : EndAlgebra K I) :
    reverseMap K (x * y) = reverseMap K y * reverseMap K x := by
  apply (matrixAlgEquiv K I).injective
  rw [reverse_matrix, map_mul, Matrix.transpose_mul, map_mul, reverse_matrix, reverse_matrix]

theorem reverse_mem_residual {x : EndAlgebra K I} (hx : x ∈ residual K I) :
    reverseMap K x ∈ residual K I := by
  rw [mem_residual_iff] at hx ⊢
  intro i
  rw [reverse_entries, hx]

theorem reverse_edge (i j : I) : reverseMap K (edge K i j) = edge K j i := by
  apply (matrixAlgEquiv K I).injective
  ext t s
  simp only [reverse_entries, edge_entries, and_comm]

theorem reverse_quadratic {i j : I} (h : i ≠ j) :
    reverseMap K (quadratic K i j) = quadratic K i j := by
  rw [quadratic_eq K h, map_neg, map_add, reverse_edge, reverse_edge, add_comm]

theorem reverse_cubic {i j : I} (h : i ≠ j) :
    reverseMap K (cubic K i j) = -cubic K i j := by
  rw [cubic_eq K h, map_sub, reverse_edge, reverse_edge, neg_sub]

end HodgeConjecture.SplitChowTranspose
