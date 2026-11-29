module

public import HodgeConjecture.Realization.Betti.ProjectiveLineSupportedPoint
public import HodgeConjecture.Realization.Betti.SingularSupportsPullback
public import HodgeConjecture.Realization.Betti.Examples.ProjectiveLineAffine

@[expose] public section

/-!
# Original singleton-supported transport by actual affine maps

Only singleton support forgetting is faithful here: its actual complement
is a contractible original affine chart. Original pair pullback and the
independently proved affine homotopy therefore preserve each point Thom
unit. No injectivity of finite-support forgetting is used.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.ProjectiveLineAffinePointTransport

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open ProjectiveLineComplexPoints ProjectiveLineAnalyticCover

abbrev space : TopCat := TopCat.of Point

theorem complement_contractible (p : Point) :
    ContractibleSpace ↥(({p} : Set Point)ᶜ) := by
  rcases finite_or_infinity p with ⟨a, rfl⟩ | rfl
  · change ContractibleSpace ↥(ProjectiveLineFinitePointSupport.complement a)
    infer_instance
  · let e : ↥(({infinity} : Set Point)ᶜ) ≃ₜ finiteOpen :=
      Homeomorph.setCongr range_finite.symm
    exact e.contractibleSpace

theorem complementCohomology_isZero (p : Point) (n : ℕ) (hn : n ≠ 0) :
    IsZero ((SubcomplexCochains.complex
      (ProjectiveLineSupportedPoint.complement p).toSSet).homology n) := by
  have := complement_contractible p
  exact (SingularContractible.isZero_cohomology ↥(({p} : Set Point)ᶜ) n hn).of_iso
    (SingularMayerVietoris.chartCohomologyIso space ({p} : Set Point)ᶜ n)

/-- Faithfulness is proved only for the actual singleton complement pair. -/
instance singleton_forget_isIso (p : Point) :
    IsIso (RelativeCochains.forget (ProjectiveLineSupportedPoint.complement p) 2) := by
  have : Mono (RelativeCochains.forget (ProjectiveLineSupportedPoint.complement p) 2) :=
    (RelativeCochains.unionSequence_exact (ProjectiveLineSupportedPoint.complement p) 1).mono_g
      ((complementCohomology_isZero p 1 (by decide)).eq_of_src _ _)
  have : Epi (RelativeCochains.forget (ProjectiveLineSupportedPoint.complement p) 2) :=
    (RelativeCochains.pairSequence_exact (ProjectiveLineSupportedPoint.complement p) 2).epi_f
      ((complementCohomology_isZero p 2 (by decide)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

theorem forget_bijective (p : Point) :
    Function.Bijective (ProjectiveLineSupportedPoint.forget p) :=
  (asIso (RelativeCochains.forget (ProjectiveLineSupportedPoint.complement p) 2)).toLinearEquiv.bijective

def unitThom (p : Point) : SingularSupports.Supported Point ({p} : Set Point) 2 :=
  ProjectiveLineSupportedPoint.supportedGysin p (SingularFiniteSupport.pointUnit p)

theorem unitThom_forget (p : Point) :
    SingularSupports.forget Point ({p} : Set Point) 2 (unitThom p) =
      ProjectiveLineBettiCohomology.coverGenerator :=
  ProjectiveLineSupportedPoint.gysin_pointUnit p

theorem singletonCondition (a : ℂ) (u : ℂˣ) (x y : Point)
    (hxy : ProjectiveLineAffine.affineMap a u x = y) :
    ProjectiveLineAffine.affineMap a u ⁻¹' ({y} : Set Point) ⊆ ({x} : Set Point) := by
  intro z hz
  apply Set.mem_singleton_iff.mpr
  apply (ProjectiveLineAffine.affineHomeomorph a u).injective
  change ProjectiveLineAffine.affineMap a u z = ProjectiveLineAffine.affineMap a u x
  exact (Set.mem_singleton_iff.mp hz).trans hxy.symm

/-- Original affine pullback between the actual singleton support pairs. -/
def singletonPullOfImage (a : ℂ) (u : ℂˣ) (x y : Point)
    (hxy : ProjectiveLineAffine.affineMap a u x = y) (n : ℕ) :
    SingularSupports.Supported Point ({y} : Set Point) n →ₗ[ℚ]
      SingularSupports.Supported Point ({x} : Set Point) n :=
  SingularSupportsPullback.pullback (ProjectiveLineAffine.affineMap a u)
    (F := ({x} : Set Point)) (G := ({y} : Set Point))
    (singletonCondition a u x y hxy) n

theorem singletonPullOfImage_unit (a : ℂ) (u : ℂˣ) (x y : Point)
    (hxy : ProjectiveLineAffine.affineMap a u x = y) :
    singletonPullOfImage a u x y hxy 2 (unitThom y) = unitThom x := by
  apply (forget_bijective x).injective
  have h := LinearMap.congr_fun
    (SingularSupportsPullback.pullback_forget (ProjectiveLineAffine.affineMap a u)
      (singletonCondition a u x y hxy) 2) (unitThom y)
  change SingularSupports.forget Point ({x} : Set Point) 2
      (singletonPullOfImage a u x y hxy 2 (unitThom y)) =
    SingularCochains.cohomologyPullback (ProjectiveLineAffine.affineMap a u) 2
      (SingularSupports.forget Point ({y} : Set Point) 2 (unitThom y)) at h
  rw [unitThom_forget, ProjectiveLineAffine.cohomologyPullback_affine] at h
  exact h.trans (unitThom_forget x).symm

def singletonPull (a : ℂ) (u : ℂˣ) (p : Point) (n : ℕ) :=
  singletonPullOfImage a u p (ProjectiveLineAffine.affineMap a u p) rfl n

theorem singletonPull_unit (a : ℂ) (u : ℂˣ) (p : Point) :
    singletonPull a u p 2 (unitThom (ProjectiveLineAffine.affineMap a u p)) = unitThom p :=
  singletonPullOfImage_unit a u p _ rfl

end HodgeConjecture.ProjectiveLineAffinePointTransport

end
