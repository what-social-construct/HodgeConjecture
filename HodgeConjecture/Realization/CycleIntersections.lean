module

public import HodgeConjecture.Realization.AmbientCycleClass
public import HodgeConjecture.Realization.Betti.SupportRemoval

@[expose] public section

/-!
# Removing the intersections of equal-degree cycle supports

Distinct integral supports of the same degree can meet only in strictly
lower degree. Removing their pairwise intersections therefore separates
the supports on complex points without removing any generic point.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.AmbientCycleClass

open AlgebraicGeometry CategoryTheory SchemeCycles OpenCycleClass

variable {Y : Scheme.{0}} (p : Y ⟶ Spec (.of ℂ)) (δ : DimensionFunction Y) (n : ℤ)
  {ι : Type*} (W : ι → IntegralClosedSubscheme Y)

/-- The points common to at least two members of the indexed family. -/
def intersections : Set Y :=
  ⋃ i, ⋃ j, ⋃ _ : i ≠ j, ((W i).val.support : Set Y) ∩ (W j).val.support

theorem isClosed_intersections [Fintype ι] : IsClosed (intersections W) :=
  isClosed_iUnion_of_finite fun i ↦ isClosed_iUnion_of_finite fun j ↦
    isClosed_iUnion_of_finite fun _ ↦
      (W i).val.support.isClosed.inter (W j).val.support.isClosed

/-- A point of degree at least n on a degree-n support is its generic point,
so it cannot belong to two distinct members. -/
theorem intersections_lt (hinj : Function.Injective W)
    (hW : ∀ i, supportDegree δ (W i) = n) : ∀ y ∈ intersections W, δ y < n := by
  intro y hy
  simp only [intersections, Set.mem_iUnion, Set.mem_inter_iff] at hy
  obtain ⟨i, j, hij, hi, hj⟩ := hy
  by_contra hn
  have he (k : ι) (hk : y ∈ (W k).val.support) : pointSupport Y y = W k := by
    have hle : y ≤ ambientGenericPoint (W k) :=
      Scheme.le_iff_specializes.mpr ((ambientGenericPoint_isGenericPoint (W k)).specializes hk)
    have hge : ambientGenericPoint (W k) ≤ y := by
      by_contra h
      have hlt := δ.strictMono (lt_iff_le_not_ge.mpr ⟨hle, h⟩)
      rw [← supportDegree, hW] at hlt
      exact hn hlt
    have heq := ((Scheme.le_iff_specializes.mp hge).antisymm (Scheme.le_iff_specializes.mp hle)).eq
    rw [heq, pointSupport_ambientGenericPoint]
  exact hij (hinj ((he i hi).symm.trans (he j hj)))

/-- Complex sections whose underlying scheme point lies in D. -/
def pointsOver (D : Set Y) : Set (Scheme.ComplexPoints p) :=
  {x | ∃ t : Spec (.of ℂ), x.hom.base t ∈ D}

theorem pointsOver_intersections_subset :
    pointsOver p (intersections W) ⊆ ⋃ i, complexSupport p (W i) := by
  rintro x ⟨t, ht⟩
  simp only [intersections, Set.mem_iUnion, Set.mem_inter_iff] at ht
  obtain ⟨i, _, _, hi, _⟩ := ht
  exact Set.mem_iUnion.mpr ⟨i, t, hi⟩

/-- Removing the common locus leaves pairwise disjoint supports on the
actual subspace of complex points. -/
theorem disjoint_off_intersections :
    Pairwise (fun i j ↦ Disjoint
      (SingularSupports.remaining _ (complexSupport p (W i)) (pointsOver p (intersections W)))
      (SingularSupports.remaining _ (complexSupport p (W j)) (pointsOver p (intersections W)))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro x ⟨t, ht⟩ ⟨s, hs⟩
  apply x.property
  refine ⟨t, ?_⟩
  simp only [intersections, Set.mem_iUnion, Set.mem_inter_iff]
  exact ⟨i, j, hij, ht, Subsingleton.elim s t ▸ hs⟩

end HodgeConjecture.AmbientCycleClass

end
