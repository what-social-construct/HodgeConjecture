module

public import HodgeConjecture.Cycles.ChowLocalization
public import HodgeConjecture.Realization.Betti.Scheme
public import HodgeConjecture.Realization.Betti.SupportedRestriction
public import HodgeConjecture.Realization.Betti.SingularSupportsPullback
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

/-!
# Restricting a supported cycle-class map to an open subscheme

Only the ambient map is given. Relative lifts on individual integral supports
force the composite with Betti pullback to kill the Chow localization kernel.
Consequently it descends to the actual open Chow quotient. No linear choice
of supported lifts or Chow-level closure operation is required.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.OpenCycleClass

open AlgebraicGeometry CategoryTheory SchemeCycles

section Generators

universe u

variable {X : Scheme.{u}} [IsNoetherian X] (δ : DimensionFunction X) (n : ℤ)

/-- The ordinary rational class of an integral support of the specified degree. -/
abbrev fundamentalClass (W : IntegralClosedSubscheme X) (hW : supportDegree δ W = n) :
    RationalChowGroup δ n :=
  rationalClassMap δ n
    ⟨fundamentalCycle ℚ W, fundamentalCycle_mem_cyclesOfDegree ℚ δ n W hW⟩

/-- A comparison on integral generators suffices on the rational Chow quotient. -/
theorem ext {A : Type*} [AddCommGroup A] [Module ℚ A]
    {f g : RationalChowGroup δ n →ₗ[ℚ] A}
    (h : ∀ W hW, f (fundamentalClass δ n W hW) = g (fundamentalClass δ n W hW)) : f = g := by
  let s := {W : IntegralClosedSubscheme X | supportDegree δ W = n}
  let e := (Finsupp.supportedEquivFinsupp (M := ℚ) (R := ℚ) s).symm
  let q := (rationalClassMap δ n).comp e.toLinearMap
  have he : f.comp q = g.comp q := by
    apply Finsupp.lhom_ext'
    intro W
    apply LinearMap.ext_ring
    have hw : q (Finsupp.single W 1) = fundamentalClass δ n W.val W.property :=
      congrArg (rationalClassMap δ n)
        (Subtype.ext (Finsupp.supportedEquivFinsupp_symm_single s W 1))
    change f (q (Finsupp.single W 1)) = g (q (Finsupp.single W 1))
    rw [hw, h]
  apply LinearMap.ext
  intro z
  obtain ⟨v, rfl⟩ := ((rationalClassMap_surjective δ n).comp e.surjective) z
  exact LinearMap.congr_fun he v

theorem restrict_closure {U : Scheme.{u}} (i : U ⟶ X) [IsOpenImmersion i]
    (W : IntegralClosedSubscheme U) (hW : supportDegree (δ.comapOpenImmersion i) W = n) :
    letI := openImmersion_isNoetherian i
    rationalChowOpenRestriction δ i n
        (fundamentalClass δ n (openClosureSubscheme i W)
          ((supportDegree_openClosureSubscheme δ i W).trans hW)) =
      fundamentalClass (δ.comapOpenImmersion i) n W hW := by
  have := openImmersion_isNoetherian i
  apply congrArg (rationalClassMap _ n)
  exact Subtype.ext (openRestriction_fundamentalCycle_of_comap_eq i ℚ _ W
    (openClosureSubscheme_comap i W))

end Generators

variable {U V Y : Scheme.{0}} (p : Y ⟶ Spec (.of ℂ))

/-- Complex points lying in the underlying closed support. -/
def complexSupport (W : IntegralClosedSubscheme Y) : Set (Scheme.ComplexPoints p) :=
  {x | ∃ t : Spec (.of ℂ), x.hom.base t ∈ W.val.support}

variable [IsNoetherian Y] (δ : DimensionFunction Y) (n : ℤ) (m : ℕ)
  (L : RationalChowGroup δ n →ₗ[ℚ] SchemeBetti.Cohomology p m)

/-- Each integral generator admits a relative lift on its own support.
There is no compatibility assumption between lifts. -/
def RespectsSupports : Prop :=
  ∀ W hW, ∃ τ : SingularSupports.Supported _ (complexSupport p W) m,
    SingularSupports.forget _ (complexSupport p W) m τ = L (fundamentalClass δ n W hW)

variable (i : U ⟶ Y) [IsOpenImmersion i]

/-- A generator disjoint from the open pulls back to zero after realization. -/
theorem pullback_eq_zero (hL : RespectsSupports p δ n m L)
    (W : IntegralClosedSubscheme Y) (hW : supportDegree δ W = n)
    (hd : ambientGenericPoint W ∉ Set.range i.base) :
    SchemeBetti.pullback (y := p) i rfl m (L (fundamentalClass δ n W hW)) = 0 := by
  obtain ⟨τ, hτ⟩ := hL W hW
  have hempty : (SchemeBetti.map (y := p) i rfl) ⁻¹' complexSupport p W ⊆ ∅ := by
    rintro x ⟨t, ht⟩
    apply hd
    apply (nonempty_openRestrictionSubscheme_iff i W).mp
    refine ⟨⟨x.hom.base t, ?_⟩⟩
    rw [Scheme.IdealSheafData.support_comap]
    exact ht
  rw [← hτ]
  have he := LinearMap.congr_fun
    (SingularSupportsPullback.pullback_forget (SchemeBetti.map (y := p) i rfl) hempty m) τ
  have hz := SingularSupports.empty_eq_zero _ m
    (SingularSupportsPullback.pullback (SchemeBetti.map (y := p) i rfl) hempty m τ)
  rw [LinearMap.comp_apply, hz, map_zero] at he
  exact he.symm

/-- The actual localization kernel lies in the kernel of the restricted realization. -/
theorem ker_le (hL : RespectsSupports p δ n m L) :
    letI := openImmersion_isNoetherian i
    LinearMap.ker (rationalChowOpenRestriction δ i n) ≤
      LinearMap.ker ((SchemeBetti.pullback (y := p) i rfl m).hom.comp L) := by
  have := openImmersion_isNoetherian i
  rw [← range_rationalChowOpenComplementPushforward_eq_ker δ i n]
  apply LinearMap.range_le_ker_iff.mpr
  let j := (openComplementIdeal i).subschemeι
  apply ext (δ.comapClosedImmersion j) n
  intro W hW
  have hd : ambientGenericPoint (closedImageSubscheme j W) ∉ Set.range i.base := by
    rw [ambientGenericPoint_closedImageSubscheme]
    change j.base (ambientGenericPoint W) ∈ (Set.range i.base)ᶜ
    rw [← range_openComplement i]
    exact Set.mem_range_self _
  have hw := (supportDegree_comapClosedImmersion δ j W).symm.trans hW
  have he := pullback_eq_zero p δ n m L i hL (closedImageSubscheme j W) hw hd
  refine Eq.trans (congrArg (fun z ↦ SchemeBetti.pullback (y := p) i rfl m (L z)) ?_) he
  apply congrArg (rationalClassMap δ n)
  exact Subtype.ext (closedImmersionPushforward_fundamentalCycle j ℚ W)

/-- Descent along the surjective open restriction. -/
def restrict (hL : RespectsSupports p δ n m L) :
    letI := openImmersion_isNoetherian i
    RationalChowGroup (δ.comapOpenImmersion i) n →ₗ[ℚ] SchemeBetti.Cohomology (i ≫ p) m :=
  letI := openImmersion_isNoetherian i
  LinearMap.liftOfSurjective (rationalChowOpenRestriction_surjective δ i n)
    ⟨_, ker_le p δ n m L i hL⟩

theorem restrict_apply (hL : RespectsSupports p δ n m L) (z : RationalChowGroup δ n) :
    restrict p δ n m L i hL (rationalChowOpenRestriction δ i n z) =
      SchemeBetti.pullback (y := p) i rfl m (L z) := by
  have := openImmersion_isNoetherian i
  exact LinearMap.equivOfSurjective_apply (rationalChowOpenRestriction_surjective δ i n)
    (ker_le p δ n m L i hL)


/-- Surjectivity forces uniqueness even without a choice of relative representatives. -/
theorem restrict_unique (hL : RespectsSupports p δ n m L) :
    letI := openImmersion_isNoetherian i
    ∀ a : RationalChowGroup (δ.comapOpenImmersion i) n →ₗ[ℚ] SchemeBetti.Cohomology (i ≫ p) m,
      (∀ z, a (rationalChowOpenRestriction δ i n z) =
        SchemeBetti.pullback (y := p) i rfl m (L z)) →
      a = restrict p δ n m L i hL := by
  have := openImmersion_isNoetherian i
  intro a ha
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := rationalChowOpenRestriction_surjective δ i n x
  exact (ha z).trans (restrict_apply p δ n m L i hL z).symm

/-- Closure computes the restriction on a single generator, even when the
ambient class has many possible cycle lifts of that generator. -/
theorem restrict_fundamentalClass (hL : RespectsSupports p δ n m L)
    (W : IntegralClosedSubscheme U) (hW : supportDegree (δ.comapOpenImmersion i) W = n) :
    letI := openImmersion_isNoetherian i
    restrict p δ n m L i hL (fundamentalClass (δ.comapOpenImmersion i) n W hW) =
      SchemeBetti.pullback (y := p) i rfl m
        (L (fundamentalClass δ n (openClosureSubscheme i W)
          ((supportDegree_openClosureSubscheme δ i W).trans hW))) := by
  have := openImmersion_isNoetherian i
  rw [← restrict_closure δ n i W hW, restrict_apply]

/-- Test an independently given open realization on the integral supports of
the open alone. There is no comparison to check on boundary generators. -/
theorem natural_iff_fundamentalClass (hL : RespectsSupports p δ n m L) :
    letI := openImmersion_isNoetherian i
    ∀ a : RationalChowGroup (δ.comapOpenImmersion i) n →ₗ[ℚ] SchemeBetti.Cohomology (i ≫ p) m,
    (∀ z, a (rationalChowOpenRestriction δ i n z) =
      SchemeBetti.pullback (y := p) i rfl m (L z)) ↔
    (∀ W hW, a (fundamentalClass (δ.comapOpenImmersion i) n W hW) =
      SchemeBetti.pullback (y := p) i rfl m
        (L (fundamentalClass δ n (openClosureSubscheme i W)
          ((supportDegree_openClosureSubscheme δ i W).trans hW)))) := by
  have := openImmersion_isNoetherian i
  intro a
  constructor
  · intro ha
    rw [restrict_unique p δ n m L i hL a ha]
    exact restrict_fundamentalClass p δ n m L i hL
  · intro ha
    have he : a = restrict p δ n m L i hL := by
      apply ext
      intro W hW
      exact (ha W hW).trans (restrict_fundamentalClass p δ n m L i hL W hW).symm
    rw [he]
    exact restrict_apply p δ n m L i hL

/-- Pull relative representatives back to the exact supports in the open. -/
theorem restrict_respectsSupports (hL : RespectsSupports p δ n m L) :
    letI := openImmersion_isNoetherian i
    RespectsSupports (i ≫ p) (δ.comapOpenImmersion i) n m (restrict p δ n m L i hL) := by
  have := openImmersion_isNoetherian i
  intro W hW
  obtain ⟨τ, hτ⟩ := hL (openClosureSubscheme i W)
    ((supportDegree_openClosureSubscheme δ i W).trans hW)
  have hs : (SchemeBetti.map (y := p) i rfl) ⁻¹' complexSupport p (openClosureSubscheme i W)
      ⊆ complexSupport (i ≫ p) W := by
    rintro x ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [← openClosureSubscheme_comap i W, Scheme.IdealSheafData.support_comap]
    exact ht
  refine ⟨SingularSupportsPullback.pullback (SchemeBetti.map (y := p) i rfl) hs m τ, ?_⟩
  rw [restrict_fundamentalClass, ← hτ]
  exact LinearMap.congr_fun
    (SingularSupportsPullback.pullback_forget (SchemeBetti.map (y := p) i rfl) hs m) τ

/-- Two successive restrictions give the naturality square of the composite,
using its actual structure-map associativity proof. -/
theorem restrict_comp (hL : RespectsSupports p δ n m L)
    (k : V ⟶ U) [IsOpenImmersion k] (z : RationalChowGroup δ n) :
    letI := openImmersion_isNoetherian i
    restrict (i ≫ p) (δ.comapOpenImmersion i) n m (restrict p δ n m L i hL) k
      (restrict_respectsSupports p δ n m L i hL) (rationalChowOpenRestriction δ (k ≫ i) n z) =
    SchemeBetti.pullback (k ≫ i) (Category.assoc k i p) m (L z) := by
  have := openImmersion_isNoetherian i
  have hc := LinearMap.congr_fun (rationalChowOpenRestriction_comp δ k i n) z
  have hb := SchemeBetti.pullback_comp (x := k ≫ i ≫ p) (y := i ≫ p) (z := p)
    k rfl i rfl m
  refine (congrArg (restrict (i ≫ p) (δ.comapOpenImmersion i) n m
    (restrict p δ n m L i hL) k (restrict_respectsSupports p δ n m L i hL)) hc.symm).trans ?_
  refine (restrict_apply (i ≫ p) (δ.comapOpenImmersion i) n m (restrict p δ n m L i hL)
    k (restrict_respectsSupports p δ n m L i hL) (rationalChowOpenRestriction δ i n z)).trans ?_
  exact (congrArg (SchemeBetti.pullback (y := i ≫ p) k rfl m)
    (restrict_apply p δ n m L i hL z)).trans (congrArg (fun f ↦ f (L z)) hb.symm)

/-- The support condition is also necessary. Apply naturality only to the
open complement of each generator and use the exact relative sequence. -/
theorem respectsSupports_iff :
    RespectsSupports p δ n m L ↔
      ∀ {X : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j],
        letI := openImmersion_isNoetherian j
        ∃! a : RationalChowGroup (δ.comapOpenImmersion j) n →ₗ[ℚ]
            SchemeBetti.Cohomology (j ≫ p) m,
          ∀ z, a (rationalChowOpenRestriction δ j n z) =
            SchemeBetti.pullback (y := p) j rfl m (L z) := by
  constructor
  · intro hL X j hj
    have := openImmersion_isNoetherian j
    exact ⟨restrict p δ n m L j hL, restrict_apply p δ n m L j hL,
      restrict_unique p δ n m L j hL⟩
  · intro h W hW
    let O : Y.Opens := ⟨(W.val.support : Set Y)ᶜ, W.val.support.isClosed.isOpen_compl⟩
    have hr : Set.range (SchemeBetti.map (y := p) O.ι rfl) = (complexSupport p W)ᶜ := by
      change Set.range (Scheme.ComplexPoints.map (y' := p) O.ι rfl) = _
      rw [Scheme.ComplexPoints.range_map_of_isOpenImmersion, Scheme.Opens.opensRange_ι]
      ext x
      change x.Mem O ↔ ¬ ∃ t : Spec (.of ℂ), x.hom.base t ∈ W.val.support
      constructor
      · rintro hx ⟨t, ht⟩
        exact ((Scheme.ComplexPoints.mem_iff t).mp hx : x.hom.base t ∉ W.val.support) ht
      · intro hx
        obtain ⟨t⟩ : Nonempty (Spec (.of ℂ)) := inferInstance
        exact (Scheme.ComplexPoints.mem_iff t).mpr (fun ht ↦ hx ⟨t, ht⟩)
    apply (SingularSupports.exists_forget_iff_pullback_eq_zero (SchemeBetti.map (y := p) O.ι rfl)
      (Scheme.ComplexPoints.isOpenEmbedding_map_of_isOpenImmersion O.ι rfl)
      (complexSupport p W) hr m _).mpr
    have := openImmersion_isNoetherian O.ι
    obtain ⟨a, ha, _⟩ := h O.ι
    have hempty : IsEmpty (W.val.comap O.ι).subscheme := by
      rw [← not_nonempty_iff, nonempty_openRestrictionSubscheme_iff, Scheme.Opens.range_ι]
      exact fun hn ↦ hn (ambientGenericPoint_isGenericPoint W).mem
    have hz : rationalChowOpenRestriction δ O.ι n (fundamentalClass δ n W hW) = 0 := by
      rw [← map_zero (rationalClassMap (δ.comapOpenImmersion O.ι) n)]
      apply congrArg (rationalClassMap _ n)
      exact Subtype.ext (openRestriction_fundamentalCycle_of_isEmpty O.ι ℚ W)
    exact (ha _).symm.trans (by rw [hz, map_zero])

end HodgeConjecture.OpenCycleClass

end
