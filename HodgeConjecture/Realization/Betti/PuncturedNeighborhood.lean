module

public import HodgeConjecture.Realization.Betti.RelativeMayerVietoris
public import HodgeConjecture.Realization.Betti.SingularSupportsPullback
public import HodgeConjecture.Realization.Betti.SingularMayerVietorisMaps
public import HodgeConjecture.Realization.Betti.Examples.ComplexPointThom

@[expose] public section

/-!
# Supported classes from punctured neighborhoods

For a closed support `F` and an open neighborhood `U`, the boundary on
`U ∖ F` followed by inverse excision gives an actual relative class on
`X`. Forgetting support gives the Mayer–Vietoris boundary for `U` and
`Fᶜ`. Exactness describes precisely the ambiguity and the range of the
resulting absolute classes. In degree two, a nowhere-zero complex function
on the punctured neighborhood supplies the positive angular class.

The neighborhood is part of the input. Vanishing off `F` alone does
not imply vanishing on a whole neighborhood of `F`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.SingularSupports

open CategoryTheory HomologicalComplex SingularMayerVietoris SingularSubcomplexes

private theorem localConnecting_restrict_left {S : SSet.{0}} (A B : S.Subcomplex) (k : ℕ) :
    homologyMap (SubcomplexCochains.restriction (show A ⊓ B ≤ A from inf_le_left)) k ≫
        RelativeMayerVietoris.localConnecting A B k = 0 := by
  unfold RelativeMayerVietoris.localConnecting RelativeMayerVietoris.intersectionCohomologyIso
  rw [homologyMapIso_hom, ← Category.assoc, ← homologyMap_comp]
  exact (RelativeCochains.intersectionSequence (RelativeUnion.localBoundary A B) k).zero

private theorem localConnecting_restrict_right {S : SSet.{0}} (A B : S.Subcomplex) (k : ℕ) :
    homologyMap (SubcomplexCochains.restriction (show A ⊓ B ≤ B from inf_le_right)) k ≫
        RelativeMayerVietoris.localConnecting A B k =
      RelativeCochains.connecting B k ≫ homologyMap (RelativeExcision.restriction A B) (k + 1) := by
  unfold RelativeExcision.restriction RelativeMayerVietoris.localConnecting
    RelativeMayerVietoris.intersectionCohomologyIso
  rw [RelativeCochains.connecting_naturality, homologyMapIso_hom,
    ← Category.assoc, ← homologyMap_comp]
  rfl

section Neighborhood

variable (X : Type) [TopologicalSpace X] (F U : Set X)
  (hF : IsClosed F) (hU : IsOpen U) (hFU : F ⊆ U)

omit [TopologicalSpace X] in
theorem puncturedCover (h : F ⊆ U) : U ∪ Fᶜ = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ or_iff_not_imp_left.mpr fun hx hf ↦ hx (h hf)

include hF hU hFU

/-- The boundary of a class on the punctured neighborhood, transported to
the original relative group by inverse excision. -/
def puncturedBoundary (k : ℕ) :
    SingularCochains.Cohomology (TopCat.of ↥(U ∩ Fᶜ)) k →ₗ[ℚ] Supported X F (k + 1) :=
  (RelativeMayerVietoris.localConnectingActual (space X) U Fᶜ k ≫
    (RelativeExcision.excisionIso (space X) U Fᶜ hU hF.isOpen_compl
      (puncturedCover X F U hFU) (k + 1)).inv).hom

/-- The sign agrees with first-minus-second restriction on the overlap. -/
theorem forget_puncturedBoundary (k : ℕ)
    (β : SingularCochains.Cohomology (TopCat.of ↥(U ∩ Fᶜ)) k) :
    forget X F (k + 1) (puncturedBoundary X F U hF hU hFU k β) =
      connecting (space X) U Fᶜ hU hF.isOpen_compl (puncturedCover X F U hFU) k β :=
  congrArg (fun f ↦ f β) (RelativeMayerVietoris.connecting_excision_forget
    (space X) U Fᶜ hU hF.isOpen_compl (puncturedCover X F U hFU) k)

/-- The absolute class vanishes exactly for differences of restrictions.
This need not make the relative class zero. -/
theorem forget_puncturedBoundary_eq_zero_iff (k : ℕ)
    (β : SingularCochains.Cohomology (TopCat.of ↥(U ∩ Fᶜ)) k) :
    forget X F (k + 1) (puncturedBoundary X F U hF hU hFU k β) = 0 ↔
      ∃ (a : SingularCochains.Cohomology (TopCat.of U) k)
        (b : SingularCochains.Cohomology (TopCat.of ↥(Fᶜ)) k),
        SingularCochains.cohomologyPullback (intersectionToLeft (space X) U Fᶜ) k a -
          SingularCochains.cohomologyPullback (intersectionToRight (space X) U Fᶜ) k b = β := by
  rw [forget_puncturedBoundary]
  have he := (intersectionSequence_exact (space X) U Fᶜ hU hF.isOpen_compl
    (puncturedCover X F U hFU) k).moduleCat_range_eq_ker
  change LinearMap.range (difference (space X) U Fᶜ k).hom =
    LinearMap.ker (connecting (space X) U Fᶜ hU hF.isOpen_compl
      (puncturedCover X F U hFU) k).hom at he
  change β ∈ LinearMap.ker
    (connecting (space X) U Fᶜ hU hF.isOpen_compl (puncturedCover X F U hFU) k).hom ↔ _
  rw [← he]
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    exact ⟨a, b, (difference_apply (space X) U Fᶜ k a b).symm.trans h⟩
  · rintro ⟨a, b, h⟩
    exact ⟨(a, b), (difference_apply (space X) U Fᶜ k a b).trans h⟩

/-- A class extending across the support in the neighborhood gives zero
already in the relative group. -/
theorem puncturedBoundary_of_neighborhood_extension (k : ℕ)
    (a : SingularCochains.Cohomology (TopCat.of U) k) :
    puncturedBoundary X F U hF hU hFU k
      (SingularCochains.cohomologyPullback (intersectionToLeft (space X) U Fᶜ) k a) = 0 := by
  have h :
      SingularCochains.cohomologyPullback (intersectionToLeft (space X) U Fᶜ) k ≫
          RelativeMayerVietoris.localConnectingActual (space X) U Fᶜ k = 0 := by
    rw [← intersection_homology_left, RelativeMayerVietoris.localConnectingActual]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, localConnecting_restrict_left,
      Limits.comp_zero]
  change (RelativeExcision.excisionIso (space X) U Fᶜ hU hF.isOpen_compl
    (puncturedCover X F U hFU) (k + 1)).inv
      ((SingularCochains.cohomologyPullback (intersectionToLeft (space X) U Fᶜ) k ≫
        RelativeMayerVietoris.localConnectingActual (space X) U Fᶜ k) a) = 0
  rw [h]
  exact map_zero _

/-- When the overlap class comes from the complement, the relative lift
is exactly its native pair boundary, independent of the neighborhood. -/
theorem puncturedBoundary_of_extension (k : ℕ)
    (b : SingularCochains.Cohomology (TopCat.of ↥(Fᶜ)) k) :
    puncturedBoundary X F U hF hU hFU k
        (SingularCochains.cohomologyPullback (intersectionToRight (space X) U Fᶜ) k b) =
      RelativeCochains.connecting (boundary X F) k
        ((chartCohomologyIso (space X) Fᶜ k).inv b) := by
  have h :
      SingularCochains.cohomologyPullback (intersectionToRight (space X) U Fᶜ) k ≫
          RelativeMayerVietoris.localConnectingActual (space X) U Fᶜ k ≫
          (RelativeExcision.excisionIso (space X) U Fᶜ hU hF.isOpen_compl
            (puncturedCover X F U hFU) (k + 1)).inv =
        (chartCohomologyIso (space X) Fᶜ k).inv ≫ RelativeCochains.connecting (boundary X F) k := by
    apply (cancel_mono (RelativeExcision.excisionIso (space X) U Fᶜ hU hF.isOpen_compl
      (puncturedCover X F U hFU) (k + 1)).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [RelativeExcision.excisionIso_hom, ← intersection_homology_right,
      RelativeMayerVietoris.localConnectingActual]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, localConnecting_restrict_right]
  exact congrArg (fun f ↦ f b) h

/-- A class extending over the complement contributes zero after forgetting. -/
theorem forget_puncturedBoundary_of_extension (k : ℕ)
    (b : SingularCochains.Cohomology (TopCat.of ↥(Fᶜ)) k) :
    forget X F (k + 1) (puncturedBoundary X F U hF hU hFU k
      (SingularCochains.cohomologyPullback (intersectionToRight (space X) U Fᶜ) k b)) = 0 := by
  apply (forget_puncturedBoundary_eq_zero_iff X F U hF hU hFU k _).mpr
  exact ⟨0, -b, by rw [map_zero, map_neg, zero_sub, neg_neg]⟩

/-- Precisely the classes vanishing on both opens arise by this construction. -/
theorem exists_puncturedBoundary_iff (k : ℕ)
    (z : SingularCochains.Cohomology (space X) (k + 1)) :
    (∃ β, forget X F (k + 1) (puncturedBoundary X F U hF hU hFU k β) = z) ↔
      SingularCochains.cohomologyPullback (subsetInclusion (space X) U) (k + 1) z = 0 ∧
      SingularCochains.cohomologyPullback (subsetInclusion (space X) Fᶜ) (k + 1) z = 0 := by
  simp only [forget_puncturedBoundary]
  have he := (unionSequence_exact (space X) U Fᶜ hU hF.isOpen_compl
    (puncturedCover X F U hFU) k).moduleCat_range_eq_ker
  rw [unionSequence_f, unionSequence_g] at he
  change z ∈ LinearMap.range
    (connecting (space X) U Fᶜ hU hF.isOpen_compl (puncturedCover X F U hFU) k).hom ↔ _
  rw [he, LinearMap.mem_ker]
  change restriction (space X) U Fᶜ (k + 1) z = (0, 0) ↔ _
  rw [restriction_apply, Prod.mk.injEq]

omit hF hU hFU in
/-- The positive angular class of a continuous map into the punctured plane. -/
def windingClass {T : TopCat.{0}} (g : T ⟶ TopCat.of PuncturedComplexCircle.Plane) :
    SingularCochains.Cohomology T 1 :=
  SingularCochains.cohomologyPullback (g ≫ TopCat.ofHom PuncturedComplexCircle.radial)
    1 CircleCohomology.coverGenerator

/-- Radial winding on the punctured neighborhood yields a degree-two
class supported on the original closed subset. -/
def windingBoundary (g : TopCat.of ↥(U ∩ Fᶜ) ⟶ TopCat.of PuncturedComplexCircle.Plane) :
    Supported X F 2 :=
  puncturedBoundary X F U hF hU hFU 1 (windingClass g)

/-- If a global complex function has all its zeros in `F`, its winding
boundary is the supported pullback of the positive complex-line Thom class. -/
theorem windingBoundary_eq_pullback
    (f : space X ⟶ TopCat.of ℂ) (hf : f ⁻¹' ({0} : Set ℂ) ⊆ F)
    (g : TopCat.of ↥(Fᶜ) ⟶ TopCat.of PuncturedComplexCircle.Plane)
    (hg : g ≫ subsetInclusion (TopCat.of ℂ) ({0} : Set ℂ)ᶜ =
      subsetInclusion (space X) Fᶜ ≫ f) :
    windingBoundary X F U hF hU hFU (intersectionToRight (space X) U Fᶜ ≫ g) =
      SingularSupportsPullback.pullback f hf 2 ComplexPointThom.thomClass := by
  unfold windingBoundary windingClass
  rw [Category.assoc, SingularCochains.cohomologyPullback_comp,
    ModuleCat.comp_apply, puncturedBoundary_of_extension,
    SingularCochains.cohomologyPullback_comp]
  exact (congrArg (fun m ↦ m
    (SingularCochains.cohomologyPullback (TopCat.ofHom PuncturedComplexCircle.radial)
      1 CircleCohomology.coverGenerator))
    (RelativeCochains.connecting_subtype_naturality f Fᶜ ({0} : Set ℂ)ᶜ
      (SingularSupportsPullback.complementCondition f hf) g hg 1)).symm

/-- A global function on the complement already has zero absolute boundary. -/
theorem forget_windingBoundary_of_extension
    (g : TopCat.of ↥(Fᶜ) ⟶ TopCat.of PuncturedComplexCircle.Plane) :
    forget X F 2 (windingBoundary X F U hF hU hFU
      (intersectionToRight (space X) U Fᶜ ≫ g)) = 0 := by
  unfold windingBoundary windingClass
  rw [Category.assoc, SingularCochains.cohomologyPullback_comp]
  exact forget_puncturedBoundary_of_extension X F U hF hU hFU 1 (windingClass g)

end Neighborhood

/-- On every open neighborhood of zero in the complex line, the coordinate
function produces the original nonzero, positively oriented Thom class. -/
theorem windingBoundary_at_zero (U : Set ℂ) (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) :
    windingBoundary ℂ {0} U isClosed_singleton hU (Set.singleton_subset_iff.mpr h0)
      (intersectionToRight (space ℂ) U ({0} : Set ℂ)ᶜ) = ComplexPointThom.thomClass := by
  have h := windingBoundary_eq_pullback ℂ {0} U isClosed_singleton hU
    (Set.singleton_subset_iff.mpr h0) (𝟙 _) Set.Subset.rfl (𝟙 _) (by simp)
  rw [Category.comp_id, SingularSupportsPullback.pullback_id] at h
  exact h

end HodgeConjecture.SingularSupports

end
