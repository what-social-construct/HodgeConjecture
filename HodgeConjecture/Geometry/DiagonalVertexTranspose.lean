module

public import HodgeConjecture.Geometry.DiagonalTranspose
public import HodgeConjecture.Geometry.DiagonalVertex

/-!
# Transposition of the coordinate vertices

The transpose exchanges the two exposing functionals of opposite rays.
It therefore exchanges the corresponding vertices over the ground field
as morphisms of schemes.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.DiagonalToric

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra MonomialChart

universe u

variable (k : Type u) [Field k] {I : Type u} [DecidableEq I] {i j : I}

theorem vertexEval_gradedTranspose (i j : I) (x : Ring k I) :
    vertexEval k i j (gradedTranspose k x) = vertexEval k j i x := by
  rw [← sum_coeff_single x, Finsupp.sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [gradedTranspose_single, vertexEval_single, vertexEval_single]
  have h : vertexHeight i j (transposeMonoid m).val = vertexHeight j i m.val := by
    change 2 * (m.val.1 : ℤ) + -m.val.2 i - -m.val.2 j =
      2 * (m.val.1 : ℤ) + m.val.2 j - m.val.2 i
    omega
  rw [h]

theorem vertex_transpose (hij : i ≠ j) :
    vertex k hij ≫ transpose k = vertex k hij.symm := by
  have hφ : vertexEval k i j (gradedTranspose k (entry k j i)) = 1 := by
    rw [gradedTranspose_entry, vertexEval_entry k hij]
  have h := specToProj_comp_map (grades k I) (entry k j i) (entry_mem k j i)
    (vertexEval k j i) (vertexEval_entry k hij.symm)
    (gradedTranspose k) (transpose_irrelevant_le k) (vertexEval k i j) hφ
    (RingHom.id k) (vertexEval_gradedTranspose k i j)
  have hid : CommRingCat.ofHom (RingHom.id k) = 𝟙 (CommRingCat.of k) := rfl
  rw [hid, Spec.map_id, Category.id_comp] at h
  have hv (a : Ring k I) (ha : a ∈ grades k I 1) (h₁ : vertexEval k i j a = 1)
      (h₂ : a = entry k i j) :
      specToProj (grades k I) a ha (vertexEval k i j) h₁ = vertex k hij := by
    subst a
    rfl
  rw [hv _ _ _ (gradedTranspose_entry k j i)] at h
  exact h

end HodgeConjecture.DiagonalToric
