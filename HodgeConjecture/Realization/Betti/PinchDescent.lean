module

public import HodgeConjecture.Realization.Betti.SupportedRestriction
public import HodgeConjecture.Realization.Betti.SingularSupportsPullback
public import HodgeConjecture.Realization.Betti.RelativeExcision

/-!
# Descent of singular cohomology through a collapse

An absolute class vanishing on an open neighborhood of a closed set A
has a lift supported away from A. The open complement of A embeds in
both X and X/A, so excision compares the two supported groups through
the same open space. Forgetting the descended support gives the desired
class on the quotient, in any degree.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.PinchDescent

open CategoryTheory HomologicalComplex Topology
open SingularSubcomplexes SingularSupports SingularSupportsPullback

variable {X Y T : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]

/-- Excision along an open embedding containing a closed support, expressed
as bijectivity of the original relative pullback along the embedding. -/
theorem openEmbedding_bijective (f : space X ⟶ space Y) (hf : IsOpenEmbedding f)
    (F : Set Y) (hF : IsClosed F) (h : F ⊆ Set.range f) (m : ℕ) :
    Function.Bijective (pullback f (Set.Subset.rfl : f ⁻¹' F ⊆ f ⁻¹' F) m) := by
  have hc : Set.range f ∪ Fᶜ = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ or_iff_not_imp_left.mpr fun hx hy ↦ hx (h hy)
  let e := TopCat.toSSet.mapIso (TopCat.isoOfHomeo (X := space X)
    (Y := space (Set.range f)) hf.isEmbedding.toHomeomorph) ≪≫
    (subsetSingularIso (space Y) (Set.range f)).symm
  let d := RelativeCochains.pullbackIso (A := boundary X (f ⁻¹' F))
    (B := RelativeUnion.localBoundary (subsetSingular (space Y) (Set.range f)) (boundary Y F))
    e rfl
  let c := RelativeExcision.excisionIso (space Y) (Set.range f) Fᶜ
    hf.isOpen_range hF.isOpen_compl hc m
  have he : pullback f (Set.Subset.rfl : f ⁻¹' F ⊆ f ⁻¹' F) m =
      (c ≪≫ homologyMapIso d m).hom.hom := by
    unfold c pullback
    rw [Iso.trans_hom, RelativeExcision.excisionIso_hom, homologyMapIso_hom,
      ← homologyMap_comp]
    congr 2
  rw [he]
  exact (c ≪≫ homologyMapIso d m).toLinearEquiv.bijective

/-- A common open neighborhood of the two supports detects bijectivity
of the supported pullback along the original map. -/
theorem supported_bijective (q : space X ⟶ space Y) (i : space T ⟶ space X)
    (hi : IsOpenEmbedding i) (hiq : IsOpenEmbedding (i ≫ q))
    (F : Set X) (G : Set Y) (hG : IsClosed G) (hq : q ⁻¹' G = F)
    (hF : F ⊆ Set.range i) (hG' : G ⊆ Set.range (i ≫ q)) (m : ℕ) :
    Function.Bijective (pullback q hq.subset m) := by
  subst F
  have h₁ := openEmbedding_bijective i hi _ (hG.preimage q.hom.continuous) hF m
  have h₂ := openEmbedding_bijective (i ≫ q) hiq G hG hG' m
  apply (Function.Bijective.of_comp_iff' h₁ _).mp
  rw [pullback_comp i q (Set.Subset.rfl : i ⁻¹' (q ⁻¹' G) ⊆ i ⁻¹' (q ⁻¹' G))
    (Set.Subset.rfl : q ⁻¹' G ⊆ q ⁻¹' G)] at h₂
  exact h₂

variable (A : Set X)

/-- Identify all points in A and keep every other point distinct. -/
def pinchSetoid : Setoid X where
  r x y := x = y ∨ x ∈ A ∧ y ∈ A
  iseqv := by
    refine ⟨fun _ ↦ Or.inl rfl, fun {_ _} h ↦ h.imp Eq.symm And.symm, ?_⟩
    rintro x y z (rfl | ⟨hx, hy⟩) h
    · exact h
    · rcases h with rfl | ⟨_, hz⟩
      · exact Or.inr ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hz⟩

/-- The space X/A with its quotient topology. -/
abbrev Pinch := Quotient (pinchSetoid A)

def pinch : space X ⟶ space (Pinch A) :=
  TopCat.ofHom ⟨Quotient.mk (pinchSetoid A), continuous_quotient_mk'⟩

theorem pinch_eq_iff (x y : X) :
    pinch A x = pinch A y ↔ x = y ∨ x ∈ A ∧ y ∈ A :=
  Quotient.eq

theorem pinch_isQuotientMap : IsQuotientMap (pinch A) :=
  isQuotientMap_quotient_mk'

theorem pinch_preimage_image {S : Set X} (hS : S ⊆ Aᶜ) :
    pinch A ⁻¹' (pinch A '' S) = S := by
  refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
  rintro x ⟨y, hy, he⟩
  rcases (pinch_eq_iff A y x).mp he with rfl | h
  · exact hy
  · exact (hS hy h.1).elim

/-- The common open chart on X and X/A is the complement of A. -/
theorem pinch_openEmbedding (hA : IsClosed A) :
    IsOpenEmbedding (subsetInclusion (space X) Aᶜ ≫ pinch A) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (subsetInclusion (space X) Aᶜ ≫ pinch A).hom.continuous ?_ ?_
  · intro x y h
    exact Subtype.ext (((pinch_eq_iff A x.val y.val).mp h).resolve_right
      (fun he ↦ x.property he.1))
  · intro S hS
    change IsOpen ((pinch A ∘ (Subtype.val : ↥(Aᶜ) → X)) '' S)
    rw [Set.image_comp, ← (pinch_isQuotientMap A).isOpen_preimage,
      pinch_preimage_image A (by rintro _ ⟨x, _, rfl⟩; exact x.property)]
    exact hA.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap S hS

/-- Every class supported on a closed set disjoint from A descends uniquely
with that support, even when A or the support is empty. -/
theorem pinch_supported_bijective (hA : IsClosed A) (F : Set X) (hF : IsClosed F)
    (hFA : F ⊆ Aᶜ) (m : ℕ) :
    Function.Bijective (pullback (pinch A) (pinch_preimage_image A hFA).subset m) := by
  have hg : IsClosed (pinch A '' F) := by
    rw [← (pinch_isQuotientMap A).isClosed_preimage, pinch_preimage_image A hFA]
    exact hF
  apply supported_bijective (pinch A) (subsetInclusion (space X) Aᶜ)
    hA.isOpen_compl.isOpenEmbedding_subtypeVal (pinch_openEmbedding A hA)
    F (pinch A '' F) hg (pinch_preimage_image A hFA)
  · exact fun x hx ↦ ⟨⟨x, hFA hx⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hFA hx⟩, rfl⟩

/-- A rational singular class vanishing on an open neighborhood of A is
the pullback of an absolute class on the quotient collapsing A. -/
theorem descends (hA : IsClosed A) (U : Set X) (hU : IsOpen U) (hAU : A ⊆ U)
    {m : ℕ} (z : SingularCochains.Cohomology (space X) m)
    (hz : SingularCochains.cohomologyPullback (subsetInclusion (space X) U) m z = 0) :
    ∃ w : SingularCochains.Cohomology (space (Pinch A)) m,
      SingularCochains.cohomologyPullback (pinch A) m w = z := by
  have hr : Set.range (subsetInclusion (space X) U) = (Uᶜ)ᶜ := by
    rw [compl_compl]
    exact Subtype.range_val
  obtain ⟨τ, hτ⟩ := (exists_forget_iff_pullback_eq_zero (subsetInclusion (space X) U)
    hU.isOpenEmbedding_subtypeVal Uᶜ hr m z).mpr hz
  have hFA : Uᶜ ⊆ Aᶜ := fun _ hx ha ↦ hx (hAU ha)
  obtain ⟨γ, hγ⟩ := (pinch_supported_bijective A hA Uᶜ hU.isClosed_compl hFA m).surjective τ
  refine ⟨forget (Pinch A) (pinch A '' Uᶜ) m γ, ?_⟩
  have he := LinearMap.congr_fun (pullback_forget (pinch A)
    (pinch_preimage_image A hFA).subset m) γ
  rw [LinearMap.comp_apply, hγ, hτ] at he
  exact he.symm

end HodgeConjecture.PinchDescent

end
