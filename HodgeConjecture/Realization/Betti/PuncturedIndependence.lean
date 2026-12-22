module

public import HodgeConjecture.Realization.Betti.WindingProduct

@[expose] public section

/-!
# Naturality and chart independence of the punctured boundary

The relative connecting map and excision commute with pullback along a
map carrying one neighborhood into another and respecting their supports.
Taking the identity gives independence under shrinking. On the intersection
of two neighborhoods a continuous unit extends across the support, so its
winding contributes zero to the relative boundary.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.SingularSupports

open CategoryTheory HomologicalComplex SingularSubcomplexes
open SingularMayerVietorisNaturality PuncturedComplexCircle

section Simplicial

variable {S T : SSet.{0}} {A B : S.Subcomplex} {C D : T.Subcomplex}
  (f : S ⟶ T) (hA : A ≤ C.preimage f) (hB : B ≤ D.preimage f)

include hB in
private theorem localCondition :
    RelativeUnion.localBoundary A B ≤
      (RelativeUnion.localBoundary C D).preimage (RelativeCochains.subcomplexMap f hA) := by
  intro n σ hσ
  exact hB _ hσ

private def localPull : RelativeCochains.complex (RelativeUnion.localBoundary C D) ⟶
    RelativeCochains.complex (RelativeUnion.localBoundary A B) :=
  RelativeCochains.pullback (RelativeCochains.subcomplexMap f hA) (localCondition f hA hB)

private theorem localRestriction_naturality :
    RelativeCochains.pullback f hB ≫ RelativeExcision.restriction A B =
      RelativeExcision.restriction C D ≫ localPull f hA hB := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  rfl

private theorem localConnecting_naturality (k : ℕ) :
    RelativeMayerVietoris.localConnecting C D k ≫ homologyMap (localPull f hA hB) (k + 1) =
      homologyMap (SubcomplexCochains.pullback (intersectionSimplexMap f hA hB)) k ≫
        RelativeMayerVietoris.localConnecting A B k := by
  unfold RelativeMayerVietoris.localConnecting RelativeMayerVietoris.intersectionCohomologyIso
    localPull
  rw [Category.assoc, RelativeCochains.connecting_naturality, homologyMapIso_hom,
    homologyMapIso_hom, ← Category.assoc, ← Category.assoc, ← homologyMap_comp,
    ← homologyMap_comp]
  rfl

end Simplicial

private theorem localConnectingActual_naturality {X Y : TopCat.{0}} (f : X ⟶ Y)
    (U V : Set X) (W Z : Set Y) (hUW : Set.MapsTo f U W) (hVZ : Set.MapsTo f V Z)
    (k : ℕ) :
    RelativeMayerVietoris.localConnectingActual Y W Z k ≫
        homologyMap (localPull (TopCat.toSSet.map f)
          (subsetCondition f U W hUW) (subsetCondition f V Z hVZ)) (k + 1) =
      SingularCochains.cohomologyPullback (intersectionMap f U V W Z hUW hVZ) k ≫
        RelativeMayerVietoris.localConnectingActual X U V k := by
  apply (cancel_epi (SingularMayerVietoris.intersectionCohomologyIso Y W Z k).hom).mp
  simp only [RelativeMayerVietoris.localConnectingActual, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, ← intersectionCohomologyIso_naturality, Category.assoc,
    Iso.hom_inv_id_assoc]
  exact localConnecting_naturality (TopCat.toSSet.map f)
    (subsetCondition f U W hUW) (subsetCondition f V Z hVZ) k

section Pullback

theorem windingClass_comp {T S : TopCat.{0}} (g : T ⟶ S) (f : S ⟶ TopCat.of Plane) :
    windingClass (g ≫ f) = SingularCochains.cohomologyPullback g 1 (windingClass f) := by
  unfold windingClass
  rw [Category.assoc, SingularCochains.cohomologyPullback_comp]
  rfl

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (f : space X ⟶ space Y) {F : Set X} {G : Set Y} (hf : f ⁻¹' G ⊆ F)
  (U : Set X) (V : Set Y) (hUV : Set.MapsTo f U V)
  (hF : IsClosed F) (hG : IsClosed G) (hU : IsOpen U) (hV : IsOpen V)
  (hFU : F ⊆ U) (hGV : G ⊆ V)

/-- The supported boundary commutes with pullback of the punctured data. -/
theorem puncturedBoundary_pullback (k : ℕ)
    (β : SingularCochains.Cohomology (TopCat.of ↥(V ∩ Gᶜ)) k) :
    SingularSupportsPullback.pullback f hf (k + 1)
        (puncturedBoundary Y G V hG hV hGV k β) =
      puncturedBoundary X F U hF hU hFU k
        (SingularCochains.cohomologyPullback (intersectionMap f U Fᶜ V Gᶜ hUV
          (SingularSupportsPullback.complementCondition f hf)) k β) := by
  let hc := SingularSupportsPullback.complementCondition f hf
  have he :
      (RelativeMayerVietoris.localConnectingActual (space Y) V Gᶜ k ≫
          (RelativeExcision.excisionIso (space Y) V Gᶜ hV hG.isOpen_compl
            (puncturedCover Y G V hGV) (k + 1)).inv) ≫
          homologyMap (RelativeCochains.pullback (TopCat.toSSet.map f)
            (subsetCondition f Fᶜ Gᶜ hc)) (k + 1) =
        SingularCochains.cohomologyPullback (intersectionMap f U Fᶜ V Gᶜ hUV hc) k ≫
          RelativeMayerVietoris.localConnectingActual (space X) U Fᶜ k ≫
          (RelativeExcision.excisionIso (space X) U Fᶜ hU hF.isOpen_compl
            (puncturedCover X F U hFU) (k + 1)).inv := by
    apply (cancel_mono (RelativeExcision.excisionIso (space X) U Fᶜ hU hF.isOpen_compl
      (puncturedCover X F U hFU) (k + 1)).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [RelativeExcision.excisionIso_hom, ← homologyMap_comp,
      localRestriction_naturality (TopCat.toSSet.map f) (subsetCondition f U V hUV)
        (subsetCondition f Fᶜ Gᶜ hc), homologyMap_comp,
      ← RelativeExcision.excisionIso_hom (space Y) V Gᶜ hV hG.isOpen_compl
        (puncturedCover Y G V hGV), Iso.inv_hom_id_assoc, localConnectingActual_naturality]
  exact congrArg (fun g ↦ g β) he

/-- Winding boundaries pull back with the actual parameter. -/
theorem windingBoundary_pullback (t : TopCat.of ↥(V ∩ Gᶜ) ⟶ TopCat.of Plane) :
    SingularSupportsPullback.pullback f hf 2 (windingBoundary Y G V hG hV hGV t) =
      windingBoundary X F U hF hU hFU (intersectionMap f U Fᶜ V Gᶜ hUV
        (SingularSupportsPullback.complementCondition f hf) ≫ t) := by
  unfold windingBoundary
  rw [windingClass_comp]
  exact puncturedBoundary_pullback f hf U V hUV hF hG hU hV hFU hGV 1 (windingClass t)

end Pullback

variable (X : Type) [TopologicalSpace X] (F U V : Set X)
  (hF : IsClosed F) (hU : IsOpen U) (hV : IsOpen V) (hFU : F ⊆ U)

/-- Inclusion of punctured neighborhoods for a fixed support. -/
def puncturedInclusion (hUV : U ⊆ V) : TopCat.of ↥(U ∩ Fᶜ) ⟶ TopCat.of ↥(V ∩ Fᶜ) :=
  intersectionMap (𝟙 (space X)) U Fᶜ V Fᶜ (fun _ hx ↦ hUV hx) (fun _ hx ↦ hx)

/-- Shrinking the neighborhood of the support preserves the relative class. -/
theorem puncturedBoundary_shrink (hUV : U ⊆ V) (k : ℕ)
    (β : SingularCochains.Cohomology (TopCat.of ↥(V ∩ Fᶜ)) k) :
    puncturedBoundary X F U hF hU hFU k
        (SingularCochains.cohomologyPullback (puncturedInclusion X F U V hUV) k β) =
      puncturedBoundary X F V hF hV (hFU.trans hUV) k β := by
  have he := puncturedBoundary_pullback (𝟙 (space X)) (F := F) (G := F) Set.Subset.rfl
    U V (fun _ hx ↦ hUV hx) hF hF hU hV hFU (hFU.trans hUV) k β
  rw [SingularSupportsPullback.pullback_id] at he
  exact he.symm

theorem windingBoundary_shrink (hUV : U ⊆ V) (t : TopCat.of ↥(V ∩ Fᶜ) ⟶ TopCat.of Plane) :
    windingBoundary X F U hF hU hFU (puncturedInclusion X F U V hUV ≫ t) =
      windingBoundary X F V hF hV (hFU.trans hUV) t := by
  unfold windingBoundary
  rw [windingClass_comp, puncturedBoundary_shrink]

variable (hFV : F ⊆ V) (t : TopCat.of ↥(U ∩ Fᶜ) ⟶ TopCat.of Plane)
  (s : TopCat.of ↥(V ∩ Fᶜ) ⟶ TopCat.of Plane) (u : TopCat.of ↥(U ∩ V) ⟶ TopCat.of Plane)

/-- On the punctured overlap a unit times a signed power changes the
original supported winding class by exactly the signed multiplicity. -/
theorem windingBoundary_eq_of_unit_mul_zpow (a : ℤ)
    (he : ∀ x : ↥((U ∩ V) ∩ Fᶜ),
      (s ⟨x.val, x.property.1.2, x.property.2⟩).val =
        (u ⟨x.val, x.property.1⟩).val * (t ⟨x.val, x.property.1.1, x.property.2⟩).val ^ a) :
    windingBoundary X F V hF hV hFV s = (a : ℚ) • windingBoundary X F U hF hU hFU t := by
  have hFW : F ⊆ U ∩ V := Set.subset_inter hFU hFV
  have hW := hU.inter hV
  rw [← windingBoundary_shrink X F (U ∩ V) V hF hW hV hFW Set.inter_subset_right,
    ← windingBoundary_shrink X F (U ∩ V) U hF hW hU hFW Set.inter_subset_left]
  have hw := windingClass_mul_zpow
    (puncturedInclusion X F (U ∩ V) U Set.inter_subset_left ≫ t)
    (SingularMayerVietoris.intersectionToLeft (space X) (U ∩ V) Fᶜ ≫ u)
    (puncturedInclusion X F (U ∩ V) V Set.inter_subset_right ≫ s) a he
  unfold windingBoundary
  rw [hw, map_add, map_smul, windingClass_comp _ u, puncturedBoundary_of_neighborhood_extension,
    zero_add]

/-- Two local parameters differing by a continuous unit on their overlap
give the same relative class, before forgetting support. -/
theorem windingBoundary_eq_of_unit
    (he : ∀ x : ↥((U ∩ V) ∩ Fᶜ),
      (s ⟨x.val, x.property.1.2, x.property.2⟩).val =
        (u ⟨x.val, x.property.1⟩).val * (t ⟨x.val, x.property.1.1, x.property.2⟩).val) :
    windingBoundary X F V hF hV hFV s = windingBoundary X F U hF hU hFU t := by
  simpa only [Int.cast_one, one_smul] using
    windingBoundary_eq_of_unit_mul_zpow X F U V hF hU hV hFU hFV t s u 1
      (fun x ↦ by rw [zpow_one]; exact he x)

end HodgeConjecture.SingularSupports

end
