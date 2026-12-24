module

public import HodgeConjecture.Geometry.DiagonalFixedLocus

/-!
# Transposition on the projective diagonal model

Negation of the character exponent preserves homogeneous degree and
reverses each ordered coordinate. Every irreducible locus stable under
this involution meets the torus, even if no point was specified as fixed.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.DiagonalToric

open ProjectiveToric DiagonalWeights AddMonoidAlgebra AlgebraicGeometry CategoryTheory

universe u

variable {I : Type u} [DecidableEq I]

local notation "S" => semigroup (weight (I := I))

theorem neg_weight (i j : I) : -weight (i,j) = weight (j,i) := neg_sub _ _

/-- Invert the characters, retaining the projective degree. -/
def transposeMonoid : S →+ S where
  toFun m := ⟨(m.val.1, -m.val.2), by
    rcases m with ⟨m,hm⟩
    change (m.1, -m.2) ∈ S
    change m ∈ AddSubmonoid.closure _ at hm
    induction hm using AddSubmonoid.closure_induction with
    | mem _ h =>
      obtain ⟨⟨i,j⟩,rfl⟩ := h
      change (1, -weight (i,j)) ∈ S
      rw [neg_weight]
      exact (generator weight (j,i)).property
    | zero =>
      change ((0 : ℕ), -(0 : I → ℤ)) ∈ S
      rw [neg_zero]
      exact (semigroup weight).zero_mem
    | add x y _ _ hx hy =>
      change (x.1 + y.1, -(x.2 + y.2)) ∈ S
      rw [neg_add]
      exact (semigroup weight).add_mem hx hy⟩
  map_zero' := Subtype.ext (Prod.ext rfl neg_zero)
  map_add' _ _ := Subtype.ext (Prod.ext rfl (neg_add _ _))

theorem transposeMonoid_generator (i j : I) :
    transposeMonoid (generator weight (i,j)) = generator weight (j,i) :=
  Subtype.ext (Prod.ext rfl (neg_weight i j))

theorem transposeMonoid_twice (m : S) : transposeMonoid (transposeMonoid m) = m :=
  Subtype.ext (Prod.ext rfl (neg_neg _))

variable (k : Type u) [Field k]

def gradedTranspose : grades k I →+*ᵍ grades k I where
  toRingHom := mapDomainRingHom k transposeMonoid
  map_mem {i x} hx := by
    rw [← sum_coeff_single x, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    change mapDomain transposeMonoid (single m _) ∈ _
    rw [mapDomain_single]
    have he : degree weight (transposeMonoid m) = i := hx m hm
    rw [← he]
    exact single_mem_gradeBy (degree weight) _ _

theorem gradedTranspose_single (m : S) (c : k) :
    gradedTranspose k (single m c) = single (transposeMonoid m) c := by
  change mapDomain transposeMonoid (single m c) = _
  rw [mapDomain_single]

theorem gradedTranspose_entry (i j : I) :
    gradedTranspose k (entry k i j) = entry k j i := by
  rw [entry, coordinate, gradedTranspose_single, transposeMonoid_generator]
  rfl

theorem gradedTranspose_twice :
    (gradedTranspose k).comp (gradedTranspose k) = GradedRingHom.id (grades k I) := by
  apply GradedRingHom.ext
  intro x
  rw [← sum_coeff_single x, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [GradedRingHom.comp_apply, gradedTranspose_single, gradedTranspose_single,
    transposeMonoid_twice, GradedRingHom.id_apply]

theorem transpose_irrelevant_le :
    HomogeneousIdeal.irrelevant (grades k I) ≤
      (HomogeneousIdeal.irrelevant (grades k I)).map (gradedTranspose k) := by
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro i hi x hx
  change x ∈ grades k I i at hx
  change x ∈ Ideal.map (gradedTranspose k) (HomogeneousIdeal.irrelevant (grades k I)).toIdeal
  have h : gradedTranspose k (gradedTranspose k x) ∈
      Ideal.map (gradedTranspose k) (HomogeneousIdeal.irrelevant (grades k I)).toIdeal :=
    Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem (grades k I) hi
      ((gradedTranspose k).map_mem hx))
  rwa [← GradedRingHom.comp_apply, gradedTranspose_twice, GradedRingHom.id_apply] at h

/-- The scheme involution interchanging the two indices. -/
def transpose : variety k I ⟶ variety k I :=
  Proj.map (gradedTranspose k) (transpose_irrelevant_le k)

theorem transpose_twice : (transpose k : variety k I ⟶ _) ≫ transpose k = 𝟙 _ := by
  unfold transpose
  rw [← Proj.map_comp]
  convert! (Proj.map_id (𝒜 := grades k I)) using 1
  congr 1
  exact gradedTranspose_twice k

def transposeIso : variety k I ≅ variety k I where
  hom := transpose k
  inv := transpose k
  hom_inv_id := transpose_twice k
  inv_hom_id := transpose_twice k

theorem supported_transpose (x : variety k I) (i j : I) :
    supported k (transpose k x) j i ↔ supported k x i j := by
  change x ∈ transpose k ⁻¹ᵁ Proj.basicOpen (grades k I) (entry k j i) ↔ _
  rw [transpose, Proj.map_preimage_basicOpen, gradedTranspose_entry]
  rfl

/-- The two nonempty coordinate opens meet on an irreducible locus.
A single point and its transpose in the locus suffice. -/
theorem meets_chart_of_transpose_pair (b : I) {Z : Set (variety k I)}
    (hZ : IsPreirreducible Z) {x : variety k I} (hx : x ∈ Z) (ht : transpose k x ∈ Z) :
    ∃ z ∈ Z, supported k z b b := by
  obtain ⟨i,j,hij⟩ := exists_supported k x
  obtain ⟨z,hz,h₁,h₂⟩ := hZ _ _
    (Proj.basicOpen (grades k I) (entry k i j)).isOpen
    (Proj.basicOpen (grades k I) (entry k j i)).isOpen
    ⟨x,hx,hij⟩ ⟨transpose k x,ht,(supported_transpose k x i j).mpr hij⟩
  refine ⟨z,hz,?_⟩
  by_contra h
  exact no_composable_pair k (b := b) (x := z) h (i := i) (j := j) (l := i) h₁ h₂

theorem meets_chart_of_transpose (b : I) {Z : Set (variety k I)}
    (hZ : IsIrreducible Z) (ht : Set.MapsTo (transpose k) Z Z) :
    ∃ x ∈ Z, supported k x b b := by
  obtain ⟨x,hx⟩ := hZ.nonempty
  exact meets_chart_of_transpose_pair k b hZ.isPreirreducible hx (ht hx)

/-- An irreducible locus in the boundary is disjoint from its transpose. -/
theorem disjoint_transpose_of_boundary (b : I) {Z : Set (variety k I)}
    (hZ : IsPreirreducible Z) (hb : ∀ x ∈ Z, ¬ supported k x b b) :
    Disjoint Z (transpose k '' Z) := by
  rw [Set.disjoint_left]
  rintro _ ht ⟨x,hx,rfl⟩
  obtain ⟨z,hz,h⟩ := meets_chart_of_transpose_pair k b hZ hx ht
  exact hb z hz h

/-- The separation holds on the entire closed image of an irreducible
translation-fixed family, including its specialization points. -/
theorem disjoint_transpose_of_translation_fixed [Fintype I] (b : I)
    (χ : Multiplicative (Lattice I) →* kˣ) (hχ : χ ≠ 1)
    {Y : Scheme.{u}} [IrreducibleSpace Y] (f : Y ⟶ variety k I)
    (hact : f ≫ MonomialAction.act (degree weight)
      (χ.comp (exponent I).toMultiplicative) = f) :
    Disjoint (closure (Set.range f)) (transpose k '' closure (Set.range f)) := by
  have hirr : IsIrreducible (Set.range f) := by
    simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ Y).image f f.continuous.continuousOn
  apply disjoint_transpose_of_boundary k b hirr.closure.isPreirreducible
  have hc : closure (Set.range f) ⊆
      (Proj.basicOpen (grades k I) (entry k b b)).carrierᶜ := by
    apply closure_minimal _ (Proj.basicOpen (grades k I) (entry k b b)).isOpen.isClosed_compl
    rintro _ ⟨y,rfl⟩
    exact not_mem_chart_of_translation_fixed k b χ hχ f hact y
  exact fun _ hx ↦ hc hx

end HodgeConjecture.DiagonalToric
