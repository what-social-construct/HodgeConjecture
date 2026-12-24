module

public import HodgeConjecture.Geometry.DiagonalToricBoundary
public import HodgeConjecture.Geometry.MonomialAction
public import Mathlib.CategoryTheory.Endomorphism

/-!
# Equivariance under permutations of the labels

Any action on the labels, in particular a Galois action on sheets,
permutes the ordered coordinates and preserves the diagonal. We use a
left action on scheme points, so pullback takes the inverse permutation.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.DiagonalToric

open ProjectiveToric DiagonalWeights AddMonoidAlgebra AlgebraicGeometry CategoryTheory

universe u

variable {I : Type u} [DecidableEq I]

theorem relabel_weight (e : Equiv.Perm I) (i j : I) :
    (fun a ↦ weight (i,j) (e.symm a)) = weight (e i,e j) := by
  funext a
  simp only [weight, Pi.sub_apply, Pi.single_apply, Equiv.symm_apply_eq]

theorem relabel_lattice_iff [Fintype I] (e : Equiv.Perm I) (x : I → ℤ) :
    (fun a ↦ x (e.symm a)) ∈ Lattice I ↔ x ∈ Lattice I := by
  rw [mem_span_weight_iff, mem_span_weight_iff, Equiv.sum_comp e.symm x]

theorem relabel_unequal_iff (e : Equiv.Perm I) (i j : I) :
    weight (e i,e j) ≠ 0 ↔ i ≠ j := by
  simp only [ne_eq, weight_eq_zero_iff, EmbeddingLike.apply_eq_iff_eq]

local notation "S" => semigroup (weight (I := I))

/-- Relabeling preserves degree and permutes exponents. -/
def relabelMonoid (e : Equiv.Perm I) : S →+ S where
  toFun m := ⟨(m.val.1, fun a ↦ m.val.2 (e.symm a)), by
    rcases m with ⟨m,hm⟩
    change (m.1, fun a ↦ m.2 (e.symm a)) ∈ S
    change m ∈ AddSubmonoid.closure _ at hm
    induction hm using AddSubmonoid.closure_induction with
    | mem _ h =>
      obtain ⟨⟨i,j⟩,rfl⟩ := h
      change (1, fun a ↦ weight (i,j) (e.symm a)) ∈ S
      rw [relabel_weight]
      exact (generator weight (e i,e j)).property
    | zero => exact AddSubmonoid.zero_mem _
    | add _ _ _ _ h₁ h₂ => exact (semigroup weight).add_mem h₁ h₂⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem relabel_generator (e : Equiv.Perm I) (i j : I) :
    relabelMonoid e (generator weight (i,j)) = generator weight (e i,e j) :=
  Subtype.ext (Prod.ext rfl (relabel_weight e i j))

variable (k : Type u) [Field k]

/-- The graded pullback sending each ordered coordinate to the relabeled one. -/
def gradedRelabel (e : Equiv.Perm I) : grades k I →+*ᵍ grades k I where
  toRingHom := mapDomainRingHom k (relabelMonoid e)
  map_mem {i x} hx := by
    rw [← sum_coeff_single x, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    change mapDomain (relabelMonoid e) (single m _) ∈ _
    rw [mapDomain_single]
    have he : degree weight (relabelMonoid e m) = i := hx m hm
    rw [← he]
    exact single_mem_gradeBy (degree weight) _ _

theorem gradedRelabel_single (e : Equiv.Perm I) (m : S) (c : k) :
    gradedRelabel k e (single m c) = single (relabelMonoid e m) c := by
  change mapDomain (relabelMonoid e) (single m c) = _
  rw [mapDomain_single]

theorem gradedRelabel_entry (e : Equiv.Perm I) (i j : I) :
    gradedRelabel k e (entry k i j) = entry k (e i) (e j) := by
  rw [entry, coordinate, gradedRelabel_single, relabel_generator]
  rfl

theorem gradedRelabel_one :
    gradedRelabel k (1 : Equiv.Perm I) = GradedRingHom.id (grades k I) := by
  apply GradedRingHom.ext
  intro x
  rw [← sum_coeff_single x, Finsupp.sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [gradedRelabel_single]; rfl

theorem gradedRelabel_comp (e f : Equiv.Perm I) :
    (gradedRelabel k e).comp (gradedRelabel k f) = gradedRelabel k (e * f) := by
  apply GradedRingHom.ext
  intro x
  rw [← sum_coeff_single x, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [GradedRingHom.comp_apply, gradedRelabel_single, gradedRelabel_single, gradedRelabel_single]
  rfl

def relabelRing (e : Equiv.Perm I) : Ring k I ≃+* Ring k I where
  toFun := gradedRelabel k e
  invFun := gradedRelabel k e⁻¹
  map_add' := map_add _
  map_mul' := map_mul _
  left_inv x := by rw [← GradedRingHom.comp_apply, gradedRelabel_comp, inv_mul_cancel,
    gradedRelabel_one, GradedRingHom.id_apply]
  right_inv x := by rw [← GradedRingHom.comp_apply, gradedRelabel_comp, mul_inv_cancel,
    gradedRelabel_one, GradedRingHom.id_apply]

theorem relabel_irrelevant_le (e : Equiv.Perm I) :
    HomogeneousIdeal.irrelevant (grades k I) ≤
      (HomogeneousIdeal.irrelevant (grades k I)).map (gradedRelabel k e) := by
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro i hi x hx
  change x ∈ grades k I i at hx
  change x ∈ Ideal.map (gradedRelabel k e) (HomogeneousIdeal.irrelevant (grades k I)).toIdeal
  have h : gradedRelabel k e (gradedRelabel k e⁻¹ x) ∈
      Ideal.map (gradedRelabel k e) (HomogeneousIdeal.irrelevant (grades k I)).toIdeal :=
    Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem (grades k I) hi
      ((gradedRelabel k e⁻¹).map_mem hx))
  rwa [← GradedRingHom.comp_apply, gradedRelabel_comp, mul_inv_cancel, gradedRelabel_one,
    GradedRingHom.id_apply] at h

/-- Left action on the projective model. -/
def relabel (e : Equiv.Perm I) : variety k I ⟶ variety k I :=
  Proj.map (gradedRelabel k e⁻¹) (relabel_irrelevant_le k e⁻¹)

theorem relabel_one : relabel k (1 : Equiv.Perm I) = 𝟙 _ := by
  unfold relabel
  convert! (Proj.map_id (𝒜 := grades k I)) using 1
  congr 1
  rw [inv_one, gradedRelabel_one]

theorem relabel_comp (e f : Equiv.Perm I) :
    relabel k e ≫ relabel k f = relabel k (f * e) := by
  unfold relabel
  rw [← Proj.map_comp]
  congr 1
  rw [gradedRelabel_comp, mul_inv_rev]

def relabelIso (e : Equiv.Perm I) : variety k I ≅ variety k I where
  hom := relabel k e
  inv := relabel k e⁻¹
  hom_inv_id := by rw [relabel_comp, inv_mul_cancel, relabel_one]
  inv_hom_id := by rw [relabel_comp, mul_inv_cancel, relabel_one]

/-- Compose with any permutation representation on the sheets. -/
def relabelAction (I : Type u) [DecidableEq I] :
    Equiv.Perm I →* CategoryTheory.Aut (variety k I) where
  toFun e := .of (relabelIso k e)
  map_one' := by
    apply CategoryTheory.Aut.ext
    apply Iso.ext
    exact relabel_one k
  map_mul' e f := by
    apply CategoryTheory.Aut.ext
    apply Iso.ext
    exact (relabel_comp k f e).symm

theorem preimage_entry (e : Equiv.Perm I) (i j : I) :
    relabel k e ⁻¹ᵁ Proj.basicOpen (grades k I) (entry k i j) =
      Proj.basicOpen (grades k I) (entry k (e.symm i) (e.symm j)) := by
  rw [relabel, Proj.map_preimage_basicOpen, gradedRelabel_entry]
  rfl

theorem preimage_diagonal (e : Equiv.Perm I) (i : I) :
    relabel k e ⁻¹ᵁ Proj.basicOpen (grades k I) (entry k i i) =
      Proj.basicOpen (grades k I) (entry k i i) := by
  rw [preimage_entry, diagonal_eq k (e.symm i) i]

theorem supported_relabel (e : Equiv.Perm I) (x : variety k I) (i j : I) :
    supported k (relabel k e x) (e i) (e j) ↔ supported k x i j := by
  change x ∈ relabel k e ⁻¹ᵁ Proj.basicOpen (grades k I) (entry k (e i) (e j)) ↔ _
  rw [preimage_entry, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

open MonomialAction in
/-- Permutations intertwine the character action with pullback of
characters by the inverse permutation. -/
theorem relabel_act (e : Equiv.Perm I) (χ : Multiplicative S →* kˣ) :
    relabel k e ≫ act (degree weight) (χ.comp (relabelMonoid e⁻¹).toMultiplicative) =
      act (degree weight) χ ≫ relabel k e := by
  unfold relabel act projMap
  rw [← Proj.map_comp, ← Proj.map_comp]
  congr 1
  apply GradedRingHom.ext
  intro x
  rw [← sum_coeff_single x, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [GradedRingHom.comp_apply, GradedRingHom.comp_apply, gradedMap_single,
    gradedRelabel_single, gradedRelabel_single, gradedMap_single]
  rfl

end HodgeConjecture.DiagonalToric

end
