module

public import HodgeConjecture.Geometry.DiagonalVertexRelabel
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Choosing a sheet on the two-label toric boundary

A boundary point has a unique source when there are only two labels.
It varies locally constantly and follows any relabeling of the point.
Conversely, the clopen fibers of such a choice carry vertex morphisms
which glue to an equivariant morphism fixed by every torus translation.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.DiagonalToric

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ProjectiveToric DiagonalWeights

variable {I G : Type} [Group G] {Y : Scheme.{0}}
  (ρ : G →* Equiv.Perm I) (d : G → (Y ⟶ Y))

/-- A clopen decomposition indexed by the sheets, carried along by the action. -/
def HasSheetLabel : Prop :=
  ∃ s : Y → I, IsLocallyConstant s ∧ ∀ (g : G) (y : Y), s (d g y) = ρ g (s y)

/-- A connected source cannot carry a choice equivariant for a transitive action. -/
theorem no_sheetLabel_of_connected [Nontrivial I] [ConnectedSpace Y]
    (ht : ∀ i j : I, ∃ g, ρ g i = j) : ¬ HasSheetLabel ρ d := by
  rintro ⟨s,hs,he⟩
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  obtain ⟨j,hj⟩ := exists_ne (s y)
  obtain ⟨g,hg⟩ := ht (s y) j
  exact hj (hg.symm.trans ((he g y).symm.trans (hs.apply_eq_of_preconnectedSpace _ _)))

variable (k : Type) [Field k] [DecidableEq I] (hpair : ∀ i j t : I, i ≠ j → t = i ∨ t = j)

include hpair in
/-- On two sheets, the source of an arrow is determined by the boundary point. -/
theorem boundary_source_unique {b : I} {x : variety k I} (hb : ¬ supported k x b b)
    {i j a c : I} (hij : supported k x i j) (hac : supported k x a c) : a = i := by
  have hne : i ≠ j := by
    rintro rfl
    exact no_composable_pair k hb hij hij
  exact (hpair i j a hne).resolve_right fun e ↦
    no_composable_pair k hb hij (e ▸ hac : supported k x j c)

include hpair in
/-- A transported boundary family determines a clopen choice of a sheet,
even on a nonreduced or disconnected parameter scheme. -/
theorem sheetLabel_of_boundary (b : I) (f : Y ⟶ variety k I)
    (hb : ∀ y, ¬ supported k (f y) b b)
    (he : ∀ g, f ≫ relabel k (ρ g) = d g ≫ f) : HasSheetLabel ρ d := by
  choose s t h using fun y ↦ exists_supported k (f y)
  refine ⟨s, IsLocallyConstant.iff_isOpen_fiber.mpr fun i ↦ ?_, ?_⟩
  · have hf : s ⁻¹' {i} = ⋃ j : I, {y : Y | supported k (f y) i j} := by
      ext y
      rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion]
      exact ⟨fun e ↦ ⟨t y, e ▸ h y⟩, fun ⟨j,hj⟩ ↦
        boundary_source_unique k hpair (hb y) hj (h y)⟩
    rw [hf]
    exact isOpen_iUnion fun j ↦
      (Proj.basicOpen (grades k I) (entry k i j)).isOpen.preimage f.continuous
  · intro g y
    have hs := (supported_relabel k (ρ g) (f y) _ _).mpr (h y)
    change supported k ((f ≫ relabel k (ρ g)) y) _ _ at hs
    rw [he] at hs
    exact boundary_source_unique k hpair (hb (d g y)) hs (h _)

include hpair in
/-- On the clopen piece labeled i use the vertex from i to the other sheet.
All identities are identities of scheme morphisms. -/
theorem exists_vertex_map_of_sheetLabel [Nontrivial I] (p : Y ⟶ Spec (.of k))
    (hp : ∀ g, d g ≫ p = p) (hs : HasSheetLabel ρ d) :
    ∃ f : Y ⟶ variety k I,
      (∀ χ : Multiplicative (Lattice I) →* kˣ, f ≫ MonomialAction.act (degree weight)
        (χ.comp (exponent I).toMultiplicative) = f) ∧
      ∀ g, f ≫ relabel k (ρ g) = d g ≫ f := by
  obtain ⟨s,hs,he⟩ := hs
  choose t ht using fun i : I ↦ exists_ne i
  let v (i : I) := vertex k (ht i).symm
  have hv (g : G) (i : I) : v i ≫ relabel k (ρ g) = v (ρ g i) := by
    have ht' := (hpair (ρ g i) (t (ρ g i)) (ρ g (t i)) (ht _).symm).resolve_left
      ((ρ g).injective.ne (ht i))
    unfold v
    rw [vertex_relabel]
    congr 1
  let U (i : I) : Y.Opens := ⟨{y | s y = i}, hs.isOpen_fiber i⟩
  have hcov : ⨆ i, (U i).ι.opensRange = ⊤ := by
    simp only [Scheme.Opens.opensRange_ι]
    exact top_unique fun y _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨s y,rfl⟩
  have hd (i j : I) (h : i ≠ j) : Disjoint (U i).ι.opensRange (U j).ι.opensRange := by
    rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι, ← TopologicalSpace.Opens.coe_disjoint]
    exact Set.disjoint_left.mpr fun y (hi : s y = i) (hj : s y = j) ↦ h (hi.symm.trans hj)
  obtain ⟨c⟩ := nonempty_isColimit_cofanMk_of (fun i ↦ (U i).ι) hcov (fun i j h ↦ hd i j h)
  let f := Cofan.IsColimit.desc c (fun i ↦ (U i).ι ≫ p ≫ v i)
  have hf (i : I) : (U i).ι ≫ f = (U i).ι ≫ p ≫ v i :=
    Cofan.IsColimit.fac c _ i
  refine ⟨f, fun χ ↦ ?_, fun g ↦ ?_⟩
  · refine Cofan.IsColimit.hom_ext c _ _ fun i ↦ ?_
    change (U i).ι ≫ f ≫ _ = (U i).ι ≫ f
    rw [← Category.assoc, hf, Category.assoc, Category.assoc, show
      v i ≫ _ = v i from vertex_act k (ht i).symm χ]
  · refine Cofan.IsColimit.hom_ext c _ _ fun i ↦ ?_
    change (U i).ι ≫ f ≫ _ = (U i).ι ≫ d g ≫ f
    have hr : Set.range ((U i).ι ≫ d g) ⊆ Set.range (U (ρ g i)).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y,rfl⟩
      exact (he g ((U i).ι y)).trans (congrArg (ρ g) y.property)
    let r := IsOpenImmersion.lift _ _ hr
    have hrf : r ≫ (U (ρ g i)).ι = (U i).ι ≫ d g := IsOpenImmersion.lift_fac _ _ hr
    rw [← Category.assoc, hf, Category.assoc, Category.assoc, hv,
      ← Category.assoc (U i).ι (d g), ← hrf, Category.assoc, hf,
      ← Category.assoc r, hrf, Category.assoc, ← Category.assoc (d g), hp]

end HodgeConjecture.DiagonalToric
