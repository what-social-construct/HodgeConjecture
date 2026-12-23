module

public import HodgeConjecture.Realization.Betti.ProjectiveLineProductFiberSupportedClass
public import HodgeConjecture.Realization.Betti.SingularSupports

/-!
# Degree-two cohomology supported on the two zero rulings

Removing both coordinate zero fibers from the product leaves the product
of two reciprocal charts. Its contractibility makes forgetting support
bijective in degree two. Extending the two relative Thom classes to the
union therefore gives the unique lifts of the two projection classes.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace HodgeConjecture.ProjectiveLineProductRulingSupport

open CategoryTheory CategoryTheory.Limits
open ProjectiveLineProductFiberSupportedClass ProjectiveLineComplexPoints
open ProjectiveLinePointSupport ProjectiveLineAnalyticCover

def firstFiber : Set ProductSpace := firstMap ⁻¹' support

def secondFiber : Set ProductSpace := secondMap ⁻¹' support

/-- The union of the two coordinate zero fibers in the product scheme's complex points. -/
def F : Set ProductSpace := firstFiber ∪ secondFiber

/-- The product comparison restricts to the product of the two punctured lines. -/
def complementHomeomorph : ↥(Fᶜ) ≃ₜ reciprocalOpen × reciprocalOpen := by
  let e : ProductSpace ≃ₜ Point × Point :=
    ProjectiveLineProductComplexPoints.pointsHomeomorph.trans
      (canonicalHomeomorph.symm.prodCongr canonicalHomeomorph.symm)
  refine (e.sets ?_).trans (Homeomorph.Set.prod reciprocalOpen reciprocalOpen)
  rw [F, Set.compl_union, reciprocalOpen_eq_puncturedOpen]
  rfl

theorem complement_contractible : ContractibleSpace ↥(Fᶜ) :=
  complementHomeomorph.contractibleSpace

theorem complementCohomology_isZero (n : ℕ) (hn : n ≠ 0) :
    IsZero ((SubcomplexCochains.complex
      (SingularSupports.boundary ProductSpace F).toSSet).homology n) := by
  have := complement_contractible
  exact (SingularContractible.isZero_cohomology ↥(Fᶜ) n hn).of_iso
    (SingularMayerVietoris.chartCohomologyIso ProductSpace Fᶜ n)

/-- Exactness for the complement pair uses the vanishing of both H¹ and H². -/
instance forget_isIso :
    IsIso (RelativeCochains.forget (SingularSupports.boundary ProductSpace F) 2) := by
  let B := SingularSupports.boundary ProductSpace F
  have : Mono (RelativeCochains.forget B 2) :=
    (RelativeCochains.unionSequence_exact B 1).mono_g
      ((complementCohomology_isZero 1 (by decide)).eq_of_src _ _)
  have : Epi (RelativeCochains.forget B 2) :=
    (RelativeCochains.pairSequence_exact B 2).epi_f
      ((complementCohomology_isZero 2 (by decide)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

theorem forget_bijective :
    Function.Bijective (SingularSupports.forget ProductSpace F 2) :=
  (asIso (RelativeCochains.forget
    (SingularSupports.boundary ProductSpace F) 2)).toLinearEquiv.bijective

/-- Use the complement identification to extend a relative class to the union. -/
def extend {B : (TopCat.toSSet.obj ProductSpace).Subcomplex}
    {S : Set ProductSpace} (h : B = SingularSupports.boundary ProductSpace S) (i : S ⊆ F)
    (z : RelativeCochains.Cohomology B 2) : SingularSupports.Supported ProductSpace F 2 := by
  subst B
  exact SingularSupports.extension ProductSpace i 2 z

theorem forget_extend {B : (TopCat.toSSet.obj ProductSpace).Subcomplex}
    {S : Set ProductSpace} (h : B = SingularSupports.boundary ProductSpace S) (i : S ⊆ F)
    (z : RelativeCochains.Cohomology B 2) :
    SingularSupports.forget ProductSpace F 2 (extend h i z) = RelativeCochains.forget B 2 z := by
  subst B
  exact LinearMap.congr_fun (SingularSupports.extension_forget ProductSpace i 2) z

/-- Extend the first fiber's relative Thom class to the union. -/
def firstLift : SingularSupports.Supported ProductSpace F 2 :=
  extend (S := firstFiber) firstComplement_eq_subsetSingular Set.subset_union_left
    firstSupportedClass

/-- Extend the second fiber's relative Thom class to the union. -/
def secondLift : SingularSupports.Supported ProductSpace F 2 :=
  extend (S := secondFiber) secondComplement_eq_subsetSingular Set.subset_union_right
    secondSupportedClass

theorem forget_firstLift :
    SingularSupports.forget ProductSpace F 2 firstLift = ProjectiveLineProductBetti.firstClass :=
  (forget_extend (S := firstFiber) firstComplement_eq_subsetSingular Set.subset_union_left
    firstSupportedClass).trans forget_firstSupportedClass

theorem forget_secondLift :
    SingularSupports.forget ProductSpace F 2 secondLift = ProjectiveLineProductBetti.secondClass :=
  (forget_extend (S := secondFiber) secondComplement_eq_subsetSingular Set.subset_union_right
    secondSupportedClass).trans forget_secondSupportedClass

end HodgeConjecture.ProjectiveLineProductRulingSupport

end
