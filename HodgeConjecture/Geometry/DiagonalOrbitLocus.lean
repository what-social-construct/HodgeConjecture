module

public import HodgeConjecture.Geometry.DiagonalRelabel

/-!
# Irreducible loci stable under transitive relabeling

A supported arrow and a relabeling starting at its target yield two
nonempty open subsets of the locus. Irreducibility puts both arrows
at a common point, which must lie in the diagonal chart. The chart
therefore meets the locus densely, even for a nonclosed image.
-/

@[expose] public section

set_option autoImplicit false

namespace HodgeConjecture.DiagonalToric

open AlgebraicGeometry CategoryTheory

universe u v

variable (k : Type u) [Field k] {I : Type u} [DecidableEq I]
    {G : Type v} [Group G] (ρ : G →* Equiv.Perm I)
    (htrans : ∀ i j : I, ∃ g, ρ g i = j) (b : I)

include htrans

/-- Setwise stability suffices to meet the chart. No point is assumed fixed. -/
theorem meets_chart_of_relabel {Z : Set (variety k I)} (hZ : IsIrreducible Z)
    (hrel : ∀ g, Set.MapsTo (relabel k (ρ g)) Z Z) :
    ∃ x ∈ Z, supported k x b b := by
  obtain ⟨x,hx⟩ := hZ.nonempty
  obtain ⟨i,j,hij⟩ := exists_supported k x
  obtain ⟨g,hg⟩ := htrans i j
  have hj := (supported_relabel k (ρ g) x i j).mpr hij
  rw [hg] at hj
  obtain ⟨y,hy,h₁,h₂⟩ := hZ.isPreirreducible _ _
    (Proj.basicOpen (grades k I) (entry k i j)).isOpen
    (Proj.basicOpen (grades k I) (entry k j (ρ g j))).isOpen
    ⟨x,hx,hij⟩ ⟨_,hrel g hx,hj⟩
  refine ⟨y,hy,?_⟩
  by_contra h
  exact no_composable_pair k h h₁ h₂

/-- The points of the locus on the diagonal chart have the same closure as the locus. -/
theorem closure_inter_chart_of_relabel {Z : Set (variety k I)} (hZ : IsIrreducible Z)
    (hrel : ∀ g, Set.MapsTo (relabel k (ρ g)) Z Z) :
    closure (Z ∩ {x | supported k x b b}) = closure Z := by
  apply Set.Subset.antisymm (closure_mono Set.inter_subset_left)
  apply closure_minimal _ isClosed_closure
  obtain ⟨x,hx,hb⟩ := meets_chart_of_relabel k ρ htrans b hZ hrel
  exact subset_closure_inter_of_isPreirreducible_of_isOpen hZ.isPreirreducible
    (Proj.basicOpen (grades k I) (entry k b b)).isOpen ⟨x,hx,hb⟩

variable {Y : Scheme.{u}} [IrreducibleSpace Y] (f : Y ⟶ variety k I)
    (hrel : ∀ g, ∃ r : Y ⟶ Y, f ≫ relabel k (ρ g) = r ≫ f)

include hrel

/-- The chart witness can be taken on the original parameter scheme.
The reparametrizations need not form a group action. -/
theorem meets_chart_of_reparametrization : ∃ y : Y, supported k (f y) b b := by
  have hZ : IsIrreducible (Set.range f) := by
    simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ Y).image f f.continuous.continuousOn
  have hm (g : G) : Set.MapsTo (relabel k (ρ g)) (Set.range f) (Set.range f) := by
    obtain ⟨r,hr⟩ := hrel g
    rintro _ ⟨y,rfl⟩
    exact ⟨r y, congrArg (fun t : Y ⟶ variety k I ↦ t y) hr.symm⟩
  obtain ⟨_,⟨y,rfl⟩,hy⟩ := meets_chart_of_relabel k ρ htrans b hZ hm
  exact ⟨y,hy⟩

theorem meets_chart_closure_range_of_reparametrization :
    ∃ x ∈ closure (Set.range f), supported k x b b := by
  obtain ⟨y,hy⟩ := meets_chart_of_reparametrization k ρ htrans b f hrel
  exact ⟨f y, subset_closure (Set.mem_range_self y), hy⟩

end HodgeConjecture.DiagonalToric
