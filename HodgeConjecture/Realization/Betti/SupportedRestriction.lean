module

public import HodgeConjecture.Realization.Betti.SingularSupports
public import HodgeConjecture.Realization.Betti.SingularHomotopy
public import HodgeConjecture.Realization.Betti.SingularMayerVietorisMaps

@[expose] public section

/-!
# Detecting support by restriction to an open complement

The exact sequence of the relative cochain complex uses the simplicial
subcomplex of the complement. Identify its restriction with pullback
along the actual open embedding, including when its source is empty.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.SingularSupports

open CategoryTheory HomologicalComplex Topology SingularSubcomplexes SingularMayerVietoris

private theorem restrict_chart (Y : TopCat.{0}) (U : Set Y) (m : ℕ) :
    RelativeCochains.restrictCohomology (subsetSingular Y U) m ≫
      (chartCohomologyIso Y U m).hom =
      SingularCochains.cohomologyPullback (subsetInclusion Y U) m := by
  rw [RelativeCochains.restrictCohomology, RelativeCochains.restriction,
    chartCohomologyIso_hom, ← homologyMap_comp, ← SubcomplexCochains.pullback_comp,
    subtypeToSubset_ι]
  rfl

/-- An absolute class comes from relative cohomology with support in `F`
exactly when it vanishes on the given open complement. -/
theorem exists_forget_iff_pullback_eq_zero {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : space X ⟶ space Y) (hf : IsOpenEmbedding f)
    (F : Set Y) (h : Set.range f = Fᶜ) (m : ℕ)
    (z : SingularCochains.Cohomology (space Y) m) :
    (∃ τ : Supported Y F m, forget Y F m τ = z) ↔
      SingularCochains.cohomologyPullback f m z = 0 := by
  have hex := (RelativeCochains.pairSequence_exact (boundary Y F) m).moduleCat_range_eq_ker
  change z ∈ LinearMap.range (RelativeCochains.pairSequence (boundary Y F) m).f.hom ↔ _
  rw [hex, LinearMap.mem_ker]
  change RelativeCochains.restrictCohomology (subsetSingular (space Y) Fᶜ) m z = 0 ↔ _
  rw [← h]
  let e := (chartCohomologyIso (space Y) (Set.range f) m).toLinearEquiv.trans
    (SingularHomotopy.homeomorphIso hf.isEmbedding.toHomeomorph m).toLinearEquiv
  rw [← e.injective.eq_iff, map_zero]
  let g : space X ⟶ TopCat.of (Set.range f) :=
    TopCat.ofHom hf.isEmbedding.toHomeomorph.toHomotopyEquiv.toFun
  have hg : g ≫ subsetInclusion (space Y) (Set.range f) = f := by ext x : 1; rfl
  change (RelativeCochains.restrictCohomology (subsetSingular (space Y) (Set.range f)) m ≫
    (chartCohomologyIso (space Y) (Set.range f) m).hom ≫
    SingularCochains.cohomologyPullback g m) z = 0 ↔ _
  rw [← Category.assoc, restrict_chart, ← SingularCochains.cohomologyPullback_comp, hg]
  exact Iff.rfl

end HodgeConjecture.SingularSupports

end
