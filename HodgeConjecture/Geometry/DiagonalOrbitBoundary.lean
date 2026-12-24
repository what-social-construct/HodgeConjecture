module

public import HodgeConjecture.Geometry.DiagonalRelabel

/-!
# Simultaneous orbits of ordered pairs on the projective boundary

Take any group acting on the labels. If the support at a boundary
point contains a whole orbit of ordered pairs, the two endpoints
belong to distinct label orbits. For a transitive action this excludes
every full pair orbit, even when there are many orbits of unequal pairs.

Consequently a morphism fixed by all pure relabelings factors uniquely
through the open torus. Equivariance with a nontrivial action on the
source is a different condition.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace HodgeConjecture.DiagonalToric

open AlgebraicGeometry CategoryTheory

universe u v

variable (k : Type u) [Field k] {I : Type u} [DecidableEq I]
    {G : Type v} [Group G] (ρ : G →* Equiv.Perm I)

/-- At a boundary point, the simultaneous orbit of (i,j) can occur in
the support only if i and j lie in distinct orbits on labels. -/
theorem boundary_orbit_separates {b : I} {x : variety k I}
    (hx : x ∉ Proj.basicOpen (grades k I) (entry k b b))
    {i j : I} (horbit : ∀ g, supported k x (ρ g i) (ρ g j)) :
    ¬ ∃ g, ρ g i = j := by
  rintro ⟨g,hg⟩
  have hij : supported k x i j := by simpa using horbit 1
  have hj := horbit g
  rw [hg] at hj
  exact no_composable_pair k hx hij hj

variable (htrans : ∀ i j : I, ∃ g, ρ g i = j)

include htrans in
/-- Under transitivity even a single complete pair orbit detects
membership in the diagonal chart. -/
theorem mem_chart_iff_pair_orbit (b : I) (x : variety k I) (i j : I) :
    x ∈ Proj.basicOpen (grades k I) (entry k b b) ↔
      ∀ g, supported k x (ρ g i) (ρ g j) := by
  refine ⟨fun hx g ↦ (mem_chart_iff k b x).mp hx _ _, fun h ↦ ?_⟩
  by_contra hx
  exact boundary_orbit_separates k ρ hx h (htrans i j)

include htrans in
/-- Stability of the support suffices, even without a fixed point. -/
theorem mem_chart_of_stable_support (b : I) (x : variety k I)
    (h : ∀ g i j, supported k x i j → supported k x (ρ g i) (ρ g j)) :
    x ∈ Proj.basicOpen (grades k I) (entry k b b) := by
  obtain ⟨i,j,hij⟩ := exists_supported k x
  exact (mem_chart_iff_pair_orbit k ρ htrans b x i j).mpr fun g ↦ h g i j hij

include htrans in
theorem mem_chart_of_fixed (b : I) (x : variety k I)
    (h : ∀ g, relabel k (ρ g) x = x) :
    x ∈ Proj.basicOpen (grades k I) (entry k b b) := by
  refine mem_chart_of_stable_support k ρ htrans b x fun g i j hij ↦ ?_
  have hg := (supported_relabel k (ρ g) x i j).mpr hij
  rwa [h g] at hg

include htrans in
/-- The factorization holds on the whole test scheme, including its nilpotents. -/
theorem fixed_factors_uniquely [Fintype I] (b : I) {Y : Scheme.{u}} (f : Y ⟶ variety k I)
    (hf : ∀ g, f ≫ relabel k (ρ g) = f) :
    ∃! t : Y ⟶ Spec (.of (AddMonoidAlgebra k (Lattice I))), t ≫ torusInclusion k b = f := by
  have hr : Set.range f ⊆ Set.range (torusInclusion k b) := by
    rintro _ ⟨y,rfl⟩
    change f y ∈ (torusInclusion k b).opensRange
    rw [torusInclusion_range]
    apply mem_chart_of_fixed k ρ htrans
    intro g
    change (f ≫ relabel k (ρ g)) y = f y
    rw [hf g]
  refine ⟨IsOpenImmersion.lift _ _ hr, IsOpenImmersion.lift_fac _ _ hr, ?_⟩
  intro t ht
  rw [← cancel_mono (torusInclusion k b), ht, IsOpenImmersion.lift_fac]

end HodgeConjecture.DiagonalToric

end
