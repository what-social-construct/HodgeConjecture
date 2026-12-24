module

public import HodgeConjecture.Geometry.DiagonalRelabel
public import HodgeConjecture.Geometry.DiagonalVertex

/-!
# Permutation of the rational coordinate vertices

Relabeling sends the vertex of an ordered pair to the vertex of the
relabeled pair as a scheme morphism. Each vertex lands in the basic
open of its own coordinate.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.DiagonalToric

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra MonomialChart

universe u

variable (k : Type u) [Field k] {I : Type u} [DecidableEq I] {i j : I}

theorem vertexEval_gradedRelabel (i j : I) (e : Equiv.Perm I) (x : Ring k I) :
    vertexEval k i j (gradedRelabel k e⁻¹ x) = vertexEval k (e i) (e j) x := by
  rw [← sum_coeff_single x, Finsupp.sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [gradedRelabel_single, vertexEval_single, vertexEval_single]
  rfl

theorem vertex_relabel (hij : i ≠ j) (e : Equiv.Perm I) :
    vertex k hij ≫ relabel k e = vertex k (e.injective.ne hij) := by
  have he : gradedRelabel k e⁻¹ (entry k (e i) (e j)) = entry k i j := by
    rw [gradedRelabel_entry]
    simp
  have hφ : vertexEval k i j (gradedRelabel k e⁻¹ (entry k (e i) (e j))) = 1 := by
    rw [he, vertexEval_entry k hij]
  have h := specToProj_comp_map (grades k I) (entry k (e i) (e j)) (entry_mem k (e i) (e j))
    (vertexEval k (e i) (e j)) (vertexEval_entry k (e.injective.ne hij))
    (gradedRelabel k e⁻¹) (relabel_irrelevant_le k e⁻¹) (vertexEval k i j) hφ
    (RingHom.id k) (vertexEval_gradedRelabel k i j e)
  have hid : CommRingCat.ofHom (RingHom.id k) = 𝟙 (CommRingCat.of k) := rfl
  rw [hid, Spec.map_id, Category.id_comp] at h
  have hv (a : Ring k I) (ha : a ∈ grades k I 1) (h₁ : vertexEval k i j a = 1)
      (h₂ : a = entry k i j) :
      specToProj (grades k I) a ha (vertexEval k i j) h₁ = vertex k hij := by
    subst a
    rfl
  rw [hv _ _ _ he] at h
  exact h

theorem supported_vertex (hij : i ≠ j) (x : Spec (.of k)) :
    supported k (vertex k hij x) i j := by
  unfold supported vertex specToProj
  rw [← Proj.opensRange_awayι _ _ (entry_mem k i j) Nat.zero_lt_one]
  exact ⟨_, rfl⟩

end HodgeConjecture.DiagonalToric
