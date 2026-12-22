module

public import HodgeConjecture.Realization.Betti.Scheme
public import HodgeConjecture.Realization.Betti.SingularHomotopy
public import HodgeConjecture.Realization.Betti.SingularMayerVietorisMaps

@[expose] public section

/-!
# Rational Betti cohomology of complementary clopen subschemes

On complex points the two open immersions identify their sources with
complementary open sets. The intersection has no singular simplices, so
Mayer–Vietoris makes the pair of actual pullbacks an isomorphism in every
degree. Either source can be empty.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.ClopenBetti

open CategoryTheory CategoryTheory.Limits Topology

section Topological

open SingularCochains SingularMayerVietoris SingularSubcomplexes

/-- The empty space has zero rational cohomology, including in degree zero. -/
theorem isZero_of_isEmpty (X : TopCat.{0}) [IsEmpty X] (m : ℕ) :
    IsZero (Cohomology X m) := by
  apply ShortComplex.isZero_homology_of_isZero_X₂
  change IsZero (ModuleCat.of ℚ (Cochain X m))
  apply ModuleCat.isZero_iff_subsingleton.mpr
  constructor
  intro φ ψ
  funext σ
  exact isEmptyElim (simplexEquivContinuous X m σ (Classical.choice inferInstance))

/-- A disjoint two-open cover has an invertible Mayer–Vietoris restriction. -/
theorem restriction_isIso (X : TopCat.{0}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (h : U = Vᶜ) (m : ℕ) :
    IsIso (restriction X U V m) := by
  have hcover : U ∪ V = Set.univ := by rw [h, Set.union_comm, Set.union_compl_self]
  have : IsEmpty ↥(U ∩ V) := ⟨fun x ↦ (h ▸ x.property.1 : x.val ∈ Vᶜ) x.property.2⟩
  have hz (n : ℕ) := isZero_of_isEmpty (TopCat.of ↥(U ∩ V)) n
  have : Epi (restriction X U V m) := by
    rw [← pairSequence_f X U V hU hV hcover m]
    apply (pairSequence_exact X U V hU hV hcover m).epi_f
    rw [pairSequence_g]
    exact (hz m).eq_of_tgt _ _
  have : Mono (restriction X U V m) := by
    cases m with
    | zero => exact mono_restriction_zero X U V hU hV hcover
    | succ n =>
      rw [← unionSequence_g X U V hU hV hcover n]
      apply (unionSequence_exact X U V hU hV hcover n).mono_g
      rw [unionSequence_f]
      exact (hz n).eq_of_src _ _
  exact isIso_of_mono_of_epi _

private theorem range_pullback {A X : TopCat.{0}} (f : A ⟶ X)
    (hf : IsOpenEmbedding f) (m : ℕ) (z : Cohomology X m) :
    (SingularHomotopy.homeomorphIso hf.isEmbedding.toHomeomorph m).toLinearEquiv
      (cohomologyPullback (subsetInclusion X (Set.range f)) m z) =
        cohomologyPullback f m z := by
  let g : A ⟶ TopCat.of (Set.range f) :=
    TopCat.ofHom hf.isEmbedding.toHomeomorph.toHomotopyEquiv.toFun
  have hg : g ≫ subsetInclusion X (Set.range f) = f := by ext x : 1; rfl
  have hc := cohomologyPullback_comp g (subsetInclusion X (Set.range f)) m
  rw [hg] at hc
  exact congrArg (fun k ↦ k z) hc.symm

/-- Restriction along two open embeddings with complementary images is bijective. -/
theorem pullback_prod_bijective {A B X : TopCat.{0}} (f : A ⟶ X) (g : B ⟶ X)
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (h : Set.range f = (Set.range g)ᶜ) (m : ℕ) :
    Function.Bijective ((cohomologyPullback f m).hom.prod (cohomologyPullback g m).hom) := by
  have := restriction_isIso X _ _ hf.isOpen_range hg.isOpen_range h m
  let d := (SingularHomotopy.homeomorphIso hf.isEmbedding.toHomeomorph m).toLinearEquiv.prodCongr
    (SingularHomotopy.homeomorphIso hg.isEmbedding.toHomeomorph m).toLinearEquiv
  let e := (asIso (restriction X (Set.range f) (Set.range g) m)).toLinearEquiv.trans d
  have he : (cohomologyPullback f m).hom.prod (cohomologyPullback g m).hom = e.toLinearMap := by
    apply LinearMap.ext
    intro z
    change _ = d (restriction X (Set.range f) (Set.range g) m z)
    rw [restriction_apply]
    exact (Prod.ext (range_pullback f hf m z) (range_pullback g hg m z)).symm
  rw [he]
  exact e.bijective

end Topological

open AlgebraicGeometry

variable {U V Y : Scheme.{0}} (p : Y ⟶ Spec (.of ℂ))
  (i : U ⟶ Y) (j : V ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
  (h : Set.range i.base = (Set.range j.base)ᶜ)

include h in
/-- The analytic images of the two immersions are complementary. -/
theorem range_complexPoints :
    Set.range (Scheme.ComplexPoints.map (y' := p) i rfl) =
      (Set.range (Scheme.ComplexPoints.map (y' := p) j rfl))ᶜ := by
  obtain ⟨pt⟩ : Nonempty (Spec (.of ℂ)) := inferInstance
  rw [Scheme.ComplexPoints.range_map_of_isOpenImmersion,
    Scheme.ComplexPoints.range_map_of_isOpenImmersion]
  ext z
  change z.Mem i.opensRange ↔ ¬ z.Mem j.opensRange
  rw [Scheme.ComplexPoints.mem_iff pt, Scheme.ComplexPoints.mem_iff pt]
  change z.hom.base pt ∈ Set.range i.base ↔ z.hom.base pt ∉ Set.range j.base
  rw [h]
  rfl

/-- The pair of scheme pullbacks splits native rational Betti cohomology. -/
def cohomologyEquiv (m : ℕ) :
    SchemeBetti.Cohomology p m ≃ₗ[ℚ]
      SchemeBetti.Cohomology (i ≫ p) m × SchemeBetti.Cohomology (j ≫ p) m :=
  LinearEquiv.ofBijective
    ((SchemeBetti.pullback (y := p) i rfl m).hom.prod
      (SchemeBetti.pullback (y := p) j rfl m).hom)
    (pullback_prod_bijective (SchemeBetti.map (y := p) i rfl) (SchemeBetti.map (y := p) j rfl)
      (Scheme.ComplexPoints.isOpenEmbedding_map_of_isOpenImmersion i rfl)
      (Scheme.ComplexPoints.isOpenEmbedding_map_of_isOpenImmersion j rfl)
      (range_complexPoints p i j h) m)

theorem cohomologyEquiv_fst (m : ℕ) (z : SchemeBetti.Cohomology p m) :
    (cohomologyEquiv p i j h m z).1 = SchemeBetti.pullback (y := p) i rfl m z := rfl

theorem cohomologyEquiv_snd (m : ℕ) (z : SchemeBetti.Cohomology p m) :
    (cohomologyEquiv p i j h m z).2 = SchemeBetti.pullback (y := p) j rfl m z := rfl

end HodgeConjecture.ClopenBetti

end
