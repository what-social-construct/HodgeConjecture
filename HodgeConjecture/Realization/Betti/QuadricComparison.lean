module

public import HodgeConjecture.Realization.Betti.QuadricSpecialization

/-!
# The comparison square for the two graph tests

The diagonal selector on ordered pairs recovers the invariant component
on the image of the graph tests. This image meets the residual pairs
in the alternating line. The symmetric transposition lies outside it.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace HodgeConjecture.QuadricComparison

open CategoryTheory SplitChowCorrespondence
open ProjectiveLineProductBetti ProjectiveLineProductGraph
open ProjectiveLineConjugation (pointMap)
open QuadricReflection QuadricRulingHomology QuadricSpecialization
open QuadricCollision InvolutionSplitting

/-- The linear action of intersection with the diagonal on ordered pairs. -/
def diagonalProjector : Module.End ℚ Pairs where
  toFun := select
  map_add' c d := by
    apply (matrixAlgEquiv ℂ Bool).injective
    ext j i
    rw [select_entries, map_add, map_add, Matrix.add_apply, Matrix.add_apply,
      select_entries, select_entries, mul_add]
  map_smul' r c := by
    apply (matrixAlgEquiv ℂ Bool).injective
    ext j i
    rw [select_entries, RingHom.id_apply, map_smul, map_smul, Matrix.smul_apply,
      Matrix.smul_apply, select_entries, mul_smul_comm]

theorem diagonalProjector_idempotent : IsIdempotentElem diagonalProjector :=
  LinearMap.ext select_idempotent

/-- Record both evaluations, with the sign of the ordered residual pair. -/
def tests : ProductH2 →ₗ[ℚ] Pairs where
  toFun := pairTests
  map_add' z w := by
    apply (matrixAlgEquiv ℂ Bool).injective
    ext j i
    rw [map_add, Matrix.add_apply, pairTests_entries, pairTests_entries, pairTests_entries]
    simp only [map_add]
    split_ifs <;> abel
  map_smul' r z := by
    apply (matrixAlgEquiv ℂ Bool).injective
    ext j i
    rw [RingHom.id_apply, map_smul, Matrix.smul_apply, pairTests_entries, pairTests_entries]
    simp only [map_smul]
    split_ifs <;> simp

theorem tests_injective : Function.Injective tests := pairTests_injective

theorem intertwines (z : ProductH2) :
    tests (average swap z) = diagonalProjector (tests z) :=
  (selector_comparison z).symm

theorem mixed_zero :
    (∀ z, (1 - diagonalProjector : Module.End ℚ Pairs) (tests (average swap z)) = 0) ∧
    (∀ z, diagonalProjector (tests ((1 - average swap : Module.End ℚ ProductH2) z)) = 0) :=
  (comparison_iff (projections swap_involutive).1 diagonalProjector_idempotent tests).mp
    intertwines

theorem off_not_in_range : off ∉ LinearMap.range tests := by
  rintro ⟨z, h⟩
  change pairTests z = off at h
  have a := pairTests_entries z false true
  have b := pairTests_entries z true false
  rw [h, off_entries] at a b
  simp only [Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true] at a b
  exact (by decide : (1 : ℚ) ≠ -1) (b.trans (congrArg Neg.neg a.symm))

theorem vanishes_iff (z : ProductH2) :
    sp (rulings z) = 0 ↔ diagonalProjector (tests z) = 0 := by
  rw [← intertwines, map_eq_zero_iff _ tests_injective, average_zero_iff, specialize_zero_iff]

/-- On this two-dimensional image, the kernel of diagonal selection is
exactly the line supplied by the shrinking sphere. -/
theorem residual_line :
    LinearMap.range tests ⊓ LinearMap.ker diagonalProjector =
      Submodule.span ℚ {tests delta} := by
  ext c
  rw [Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨⟨z,rfl⟩,h⟩
    have h' : z ∈ LinearMap.ker specialize := (vanishes_iff z).mpr h
    rw [specialize_kernel, Submodule.mem_span_singleton] at h'
    obtain ⟨r,rfl⟩ := h'
    exact ⟨r, (map_smul tests r delta).symm⟩
  · rintro ⟨r,rfl⟩
    rw [← map_smul]
    refine ⟨⟨_,rfl⟩,(vanishes_iff _).mp ?_⟩
    rw [map_smul, rulings_delta, map_smul, sp_vanishingCycle, smul_zero]

end HodgeConjecture.QuadricComparison

end
