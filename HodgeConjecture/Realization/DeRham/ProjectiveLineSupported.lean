module

public import HodgeConjecture.Realization.OpenCycleClass
public import HodgeConjecture.Realization.Betti.ProjectiveLineAffinePointTransport
public import HodgeConjecture.Realization.Betti.ProjectiveLineProductFiberSupportedClass
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

@[expose] public section

/-!
# The geometric class of every zero-cycle generator on the complex projective line

The structural grading makes each integral degree-zero support a closed point.
Over ℂ its complex support is exactly one section. On P¹ the original oriented
point Thom class pulls back along the canonical comparison of topologies to this
exact support. Forgetting it gives the existing rational Chow class in Betti
cohomology, so open restriction applies to the original realization.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory SchemeCycles

/-- An integral generator of structural degree zero on any locally finite type
complex scheme has exactly one complex point. -/
theorem OpenCycleClass.complexSupport_eq_singleton_of_degree_zero {Y : Scheme.{0}}
    (p : Y ⟶ Spec (.of ℂ)) [LocallyOfFiniteType p] (W : IntegralClosedSubscheme Y)
    (hW : supportDegree (DimensionFunction.ofLocallyOfFiniteType ℂ Y p) W = 0) :
    ∃ x : Scheme.ComplexPoints p, complexSupport p W = {x} := by
  have hs : (W.val.support : Set Y) = {ambientGenericPoint W} := by
    apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr (ambientGenericPoint_isGenericPoint W).mem)
    intro y hy
    have hle : y ≤ ambientGenericPoint W :=
      Scheme.le_iff_specializes.mpr ((ambientGenericPoint_isGenericPoint W).specializes hy)
    have hge : ambientGenericPoint W ≤ y := by
      by_contra hn
      have hlt := (DimensionFunction.ofLocallyOfFiniteType ℂ Y p).strictMono
        (lt_iff_le_not_ge.mpr ⟨hle, hn⟩)
      rw [← supportDegree, hW] at hlt
      exact (DimensionFunction.ofLocallyOfFiniteType_nonneg ℂ Y p y).not_gt hlt
    exact ((Scheme.le_iff_specializes.mp hge).antisymm (Scheme.le_iff_specializes.mp hle)).eq
  have hc : IsClosed ({ambientGenericPoint W} : Set Y) := hs ▸ W.val.support.isClosed
  refine ⟨⟨pointOfClosedPoint p _ hc, pointOfClosedPoint_comp p _ hc⟩, ?_⟩
  ext x
  change (∃ t : Spec (.of ℂ), x.hom.base t ∈ (W.val.support : Set Y)) ↔ _
  rw [hs]
  constructor
  · rintro ⟨t, ht⟩
    apply Set.mem_singleton_iff.mpr
    apply Scheme.ComplexPoints.ext
    apply ext_of_apply_closedPoint_eq p x.hom_comp (pointOfClosedPoint_comp p _ hc)
    rw [pointOfClosedPoint_apply, Subsingleton.elim (IsLocalRing.closedPoint ℂ) t]
    exact ht
  · rintro rfl
    exact ⟨default, pointOfClosedPoint_apply p _ hc _⟩

namespace ProjectiveLineProductBetti

open ProjectiveLineCycles OpenCycleClass ProjectiveLineComplexPoints
open ProjectiveLineAffinePointTransport ProjectiveLineProductFiberSupportedClass

variable (W : IntegralClosedSubscheme (projectiveLine ℂ))
  (hW : supportDegree (dimensionFunction ℂ) W = 0)

/-- The unique section over the generator in the original point model. -/
def supportPoint : Point :=
  canonicalHomeomorph.symm (complexSupport_eq_singleton_of_degree_zero lineStructure W hW).choose

theorem preimage_supportPoint :
    lineComparison ⁻¹' ({supportPoint W hW} : Set Point) = complexSupport lineStructure W := by
  rw [(complexSupport_eq_singleton_of_degree_zero lineStructure W hW).choose_spec]
  ext x
  exact canonicalHomeomorph.symm.injective.eq_iff

/-- The oriented relative Thom unit transported to the exact complex support
of the degree-zero generator. -/
def pointThom : SingularSupports.Supported _ (complexSupport lineStructure W) 2 :=
  SingularSupportsPullback.pullback lineComparison (preimage_supportPoint W hW).le 2
    (unitThom (supportPoint W hW))

/-- The Thom unit gives the actual rational Chow realization on the generator. -/
theorem forget_pointThom :
    SingularSupports.forget _ (complexSupport lineStructure W) 2 (pointThom W hW) =
      canonicalCycleClass (fundamentalClass (dimensionFunction ℂ) 0 W hW) := by
  have h := LinearMap.congr_fun
    (SingularSupportsPullback.pullback_forget lineComparison (preimage_supportPoint W hW).le 2)
    (unitThom (supportPoint W hW))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, unitThom_forget] at h
  refine h.trans ?_
  change canonicalBettiEquiv ProjectiveLineBettiCohomology.coverGenerator =
    canonicalBettiEquiv (ProjectiveLineBettiCycleClass.cycleClass
      (fundamentalClass (dimensionFunction ℂ) 0 W hW))
  rw [fundamentalClass, ProjectiveLineBettiCycleClass.cycleClass_classMap]
  change _ = canonicalBettiEquiv (coefficientSum ℂ ℚ (Finsupp.single W 1) • _)
  rw [coefficientSum_single, one_smul]

/-- On a single integral zero-cycle support the relative lift is unique,
since the complement is an original contractible affine chart. -/
theorem pointThom_unique (τ : SingularSupports.Supported _ (complexSupport lineStructure W) 2)
    (hτ : SingularSupports.forget _ (complexSupport lineStructure W) 2 τ =
      canonicalCycleClass (fundamentalClass (dimensionFunction ℂ) 0 W hW)) :
    τ = pointThom W hW := by
  let F := complexSupport lineStructure W
  have hc : ContractibleSpace ↥(Fᶜ) := by
    have := complement_contractible (supportPoint W hW)
    let e : ↥(Fᶜ) ≃ₜ ↥(({supportPoint W hW} : Set Point)ᶜ) :=
      canonicalHomeomorph.symm.subtype (by
        intro x
        unfold F
        rw [← preimage_supportPoint W hW]
        rfl)
    exact e.contractibleSpace
  have hz := (SingularContractible.isZero_cohomology ↥(Fᶜ) 1 (by decide)).of_iso
    (SingularMayerVietoris.chartCohomologyIso (SchemeBetti.space lineStructure) Fᶜ 1)
  have hm : Mono (RelativeCochains.forget (SingularSupports.boundary _ F) 2) :=
    (RelativeCochains.unionSequence_exact (SingularSupports.boundary _ F) 1).mono_g
      (hz.eq_of_src _ _)
  exact (ModuleCat.mono_iff_injective _).mp hm (hτ.trans (forget_pointThom W hW).symm)

/-- The original canonical P¹ class admits natural restrictions to every open. -/
theorem canonicalCycleClass_respectsSupports :
    RespectsSupports lineStructure (dimensionFunction ℂ) 0 2 canonicalCycleClass :=
  fun W hW ↦ ⟨pointThom W hW, forget_pointThom W hW⟩

end ProjectiveLineProductBetti

end HodgeConjecture

end
