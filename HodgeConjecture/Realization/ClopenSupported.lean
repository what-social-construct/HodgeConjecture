module

public import HodgeConjecture.Realization.AmbientCycleClass
public import HodgeConjecture.Realization.ClopenNaturality
public import Mathlib.Topology.LocalAtTarget

@[expose] public section

/-!
# Gluing supported cycle classes on complementary clopens

On the complement of any integral support, the two clopen pieces still
give a disjoint open cover. Their two pullbacks detect vanishing there.
This lets the actual relative lifts on the pieces give an ambient relative
lift without identifying the pieces or requiring either to be nonempty.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.ClopenBetti

open CategoryTheory Topology

section Topological

open SingularCochains SingularSubcomplexes SingularSupports

variable {A B X : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]

private def onComplement (f : space A ⟶ space X) (F : Set X) :
    TopCat.of ↥(f ⁻¹' Fᶜ) ⟶ TopCat.of ↥(Fᶜ) :=
  TopCat.ofHom ⟨Fᶜ.restrictPreimage f, f.hom.continuous.restrictPreimage⟩

private theorem zero_onComplement (f : space A ⟶ space X) (F : Set X) (hF : IsClosed F)
    (m : ℕ) (z : Cohomology (space X) m)
    (ha : ∃ τ : Supported A (f ⁻¹' F) m, forget A _ m τ = cohomologyPullback f m z) :
    cohomologyPullback (onComplement f F) m
      (cohomologyPullback (subsetInclusion (space X) Fᶜ) m z) = 0 := by
  have he : onComplement f F ≫ subsetInclusion (space X) Fᶜ =
      subsetInclusion (space A) (f ⁻¹' F)ᶜ ≫ f := rfl
  rw [← ModuleCat.comp_apply, ← cohomologyPullback_comp, he, cohomologyPullback_comp]
  exact (exists_forget_iff_pullback_eq_zero (subsetInclusion (space A) (f ⁻¹' F)ᶜ)
    (hF.preimage f.hom.continuous).isOpen_compl.isOpenEmbedding_subtypeVal
    (f ⁻¹' F) Subtype.range_val m _).mp ha

/-- Relative liftability on a closed subset follows from liftability on its
two inverse images under complementary open embeddings. -/
theorem exists_forget_of_clopen (f : space A ⟶ space X) (g : space B ⟶ space X)
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) (h : Set.range f = (Set.range g)ᶜ)
    (F : Set X) (hF : IsClosed F) (m : ℕ) (z : Cohomology (space X) m)
    (ha : ∃ τ : Supported A (f ⁻¹' F) m, forget A _ m τ = cohomologyPullback f m z)
    (hb : ∃ τ : Supported B (g ⁻¹' F) m, forget B _ m τ = cohomologyPullback g m z) :
    ∃ τ : Supported X F m, forget X F m τ = z := by
  apply (exists_forget_iff_pullback_eq_zero (subsetInclusion (space X) Fᶜ)
    hF.isOpen_compl.isOpenEmbedding_subtypeVal F Subtype.range_val m z).mpr
  have hr : Set.range (onComplement f F) = (Set.range (onComplement g F))ᶜ := by
    change Set.range (Fᶜ.restrictPreimage f) = (Set.range (Fᶜ.restrictPreimage g))ᶜ
    rw [Set.range_restrictPreimage, Set.range_restrictPreimage, h]
    rfl
  apply (pullback_prod_bijective (onComplement f F) (onComplement g F)
    (hf.restrictPreimage Fᶜ) (hg.restrictPreimage Fᶜ) hr m).injective
  rw [map_zero]
  exact Prod.ext (zero_onComplement f F hF m z ha) (zero_onComplement g F hF m z hb)

end Topological

open AlgebraicGeometry SchemeCycles ClopenChow OpenCycleClass

variable {U V Y : Scheme.{0}} [IsNoetherian Y]
  (p : Y ⟶ Spec (.of ℂ)) (δ : DimensionFunction Y)
  (i : U ⟶ Y) (j : V ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
  (h : Set.range i.base = (Set.range j.base)ᶜ) (n : ℤ) (m : ℕ)
  (a : Component δ i n →ₗ[ℚ] SchemeBetti.Cohomology (i ≫ p) m)
  (b : Component δ j n →ₗ[ℚ] SchemeBetti.Cohomology (j ≫ p) m)

/-- For every open immersion, a supported realization on the open carries
each restricted generator to a class supported on the exact inverse image. -/
theorem exists_forget_restrict_fundamentalClass
    (ha : letI := openImmersion_isNoetherian i
          RespectsSupports (i ≫ p) (δ.comapOpenImmersion i) n m a)
    (W : IntegralClosedSubscheme Y) (hW : supportDegree δ W = n) :
    ∃ τ : SingularSupports.Supported _
        ((SchemeBetti.map (y := p) i rfl) ⁻¹' complexSupport p W) m,
      SingularSupports.forget _ _ m τ =
        a (rationalChowOpenRestriction δ i n (fundamentalClass δ n W hW)) := by
  have := openImmersion_isNoetherian i
  by_cases hn : Nonempty (W.val.comap i).subscheme
  · let D := openRestrictionSubscheme i W
    have hd := (supportDegree_openRestrictionSubscheme δ i W).trans hW
    have hs : (SchemeBetti.map (y := p) i rfl) ⁻¹' complexSupport p W =
        complexSupport (i ≫ p) D := by
      ext x
      change (∃ t, (SchemeBetti.map (y := p) i rfl x).hom.base t ∈ W.val.support) ↔
        ∃ t, x.hom.base t ∈ (W.val.comap i).support
      rw [Scheme.IdealSheafData.support_comap]
      rfl
    have he : rationalChowOpenRestriction δ i n (fundamentalClass δ n W hW) =
        fundamentalClass (δ.comapOpenImmersion i) n D hd := by
      apply congrArg (rationalClassMap _ n)
      exact Subtype.ext (openRestriction_fundamentalCycle_of_nonempty i ℚ W)
    rw [hs, he]
    exact ha D hd
  · have : IsEmpty (W.val.comap i).subscheme := not_nonempty_iff.mp hn
    have hz : rationalChowOpenRestriction δ i n (fundamentalClass δ n W hW) = 0 := by
      rw [← map_zero (rationalClassMap (δ.comapOpenImmersion i) n)]
      apply congrArg (rationalClassMap _ n)
      exact Subtype.ext (openRestriction_fundamentalCycle_of_isEmpty i ℚ W)
    exact ⟨0, by rw [hz, map_zero, map_zero]⟩

/-- Gluing two supported realizations preserves the support property on every
integral generator, hence induces compatible maps on all open subschemes. -/
theorem cycleClass_respectsSupports
    (ha : letI := openImmersion_isNoetherian i
          RespectsSupports (i ≫ p) (δ.comapOpenImmersion i) n m a)
    (hb : letI := openImmersion_isNoetherian j
          RespectsSupports (j ≫ p) (δ.comapOpenImmersion j) n m b) :
    RespectsSupports p δ n m (cycleClass p δ i j h n m a b) := by
  intro W hW
  have hr := cycleClass_restrict p δ i j h n m a b (fundamentalClass δ n W hW)
  apply exists_forget_of_clopen (SchemeBetti.map (y := p) i rfl)
    (SchemeBetti.map (y := p) j rfl)
    (Scheme.ComplexPoints.isOpenEmbedding_map_of_isOpenImmersion i rfl)
    (Scheme.ComplexPoints.isOpenEmbedding_map_of_isOpenImmersion j rfl)
    (range_complexPoints p i j h) (complexSupport p W)
    (AmbientCycleClass.isClosed_complexSupport p W) m
  · obtain ⟨τ, hτ⟩ := exists_forget_restrict_fundamentalClass p δ i n m a ha W hW
    exact ⟨τ, hτ.trans hr.1.symm⟩
  · obtain ⟨τ, hτ⟩ := exists_forget_restrict_fundamentalClass p δ j n m b hb W hW
    exact ⟨τ, hτ.trans hr.2.symm⟩

/-- The full support condition on the glued map is equivalent to the same
condition on both components. -/
theorem cycleClass_respectsSupports_iff :
    RespectsSupports p δ n m (cycleClass p δ i j h n m a b) ↔
      (letI := openImmersion_isNoetherian i
       RespectsSupports (i ≫ p) (δ.comapOpenImmersion i) n m a) ∧
      (letI := openImmersion_isNoetherian j
       RespectsSupports (j ≫ p) (δ.comapOpenImmersion j) n m b) := by
  constructor
  · intro hL
    have := openImmersion_isNoetherian i
    have := openImmersion_isNoetherian j
    let L := cycleClass p δ i j h n m a b
    have he₁ := restrict_unique p δ n m L i hL a
      (fun z ↦ (cycleClass_restrict p δ i j h n m a b z).1.symm)
    have he₂ := restrict_unique p δ n m L j hL b
      (fun z ↦ (cycleClass_restrict p δ i j h n m a b z).2.symm)
    exact ⟨he₁.symm ▸ restrict_respectsSupports p δ n m L i hL,
      he₂.symm ▸ restrict_respectsSupports p δ n m L j hL⟩
  · exact fun hh ↦ cycleClass_respectsSupports p δ i j h n m a b hh.1 hh.2

end HodgeConjecture.ClopenBetti

end
