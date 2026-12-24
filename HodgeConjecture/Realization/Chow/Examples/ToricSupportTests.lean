module

public import HodgeConjecture.Geometry.DiagonalVertex
public import HodgeConjecture.Realization.Chow.ToricTransposeExclusion

/-!
# Testing the logical strength of toric support

A constant vertex supplies a sign-independent flip-equivariant family
even when the comparison does not vanish on any edge. The test uses
the diagonal embedding as the proposed image in the algebra of all
split correspondences. It makes no assertion about a Hodge class.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ToricSupportTests

open AlgebraicGeometry CategoryTheory DiagonalToric
open SplitChowCorrespondence SplitChowDiagonal SplitChowTranspose SplitResidualProbes
open SplitResidualObstruction ToricResidualExclusion

variable {I : Type} [DecidableEq I] [Fintype I]
  {Z H : Type*} [AddCommGroup Z] [Module ℚ Z] [AddCommGroup H] [Module ℚ H]
  (K : Type) [Field K] (cl : Z →ₗ[ℚ] H) (L : EndAlgebra K I →ₗ[ℚ] H)
  {i j : I}

def vertexSupport (hij : i ≠ j) :
    ToricResidualExclusion.Support K cl L (Spec (.of ℚ)) where
  point _ _ := vertex ℚ hij
  neg _ _ := rfl
  equivariant t _ _ _ _ := vertex_act ℚ hij (flipCharacter t)

theorem diagonal_covers (I : Type) [DecidableEq I] [Fintype I] :
    Covers K (diagonalLinear K I) LinearMap.id ⊤ := by
  intro x _
  let a := fun i ↦ matrixAlgEquiv K I x i i
  let z := diagonalLinear K I a
  have hx : x - z ∈ residual K I := by
    rw [mem_residual_iff]
    intro b
    rw [map_sub, Matrix.sub_apply, matrix_diagonalLinear, Matrix.diagonal_apply_eq]
    exact sub_self _
  exact Submodule.mem_sup.mpr ⟨z,⟨a,rfl⟩,x - z,⟨_,hx,rfl⟩,add_sub_cancel _ _⟩

theorem edge_survives (hij : i ≠ j) :
    obstruction K (diagonalLinear K I) LinearMap.id (edge K i j) ≠ 0 := by
  intro h
  obtain ⟨a,ha⟩ := (obstruction_eq_zero_iff K _ _ _).mp h
  change diagonalLinear K I a = edge K i j at ha
  have he := congrArg (fun x ↦ matrixAlgEquiv K I x j i) ha
  simp only [matrix_diagonalLinear, Matrix.diagonal_apply_ne _ hij.symm,
    edge_entries] at he
  simp at he

/-- Even with coverage and an irreducible test scheme, the support axioms
alone do not force intersection with the transpose. -/
theorem vertex_fails_intersection (hij : i ≠ j) :
    ¬ MeetsTranspose K (diagonalLinear K I) LinearMap.id
      (vertexSupport K _ _ hij) := by
  intro h
  exact edge_survives K hij (vanishes_of_transpose K _ _ _ h i j hij)

end HodgeConjecture.ToricSupportTests
