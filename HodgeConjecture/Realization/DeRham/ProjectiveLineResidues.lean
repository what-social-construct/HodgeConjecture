module

public import HodgeConjecture.Realization.CycleResidues
public import HodgeConjecture.Realization.DeRham.ProjectiveLineSupported

@[expose] public section

/-!
# The residue criterion on the complex projective line

For a rational zero-cycle the sum of the oriented point classes comes from
the punctured line precisely when the coefficient degree vanishes. We
apply this to actual principal divisors before passing to Chow. The final
comparison identifies the resulting map with the original realization.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.ProjectiveLineProductBetti

open AlgebraicGeometry SchemeCycles ProjectiveLineCycles AmbientCycleClass
open ProjectiveLineAffinePointTransport ProjectiveLineProductFiberSupportedClass

/-- Every transported point Thom unit has the same absolute orientation. -/
theorem absolute_pointThom (W : IntegralClosedSubscheme (projectiveLine ℂ))
    (hW : supportDegree (dimensionFunction ℂ) W = 0) :
    absolute lineStructure (dimensionFunction ℂ) 0 2 pointThom W hW = lineGenerator := by
  have h := LinearMap.congr_fun
    (SingularSupportsPullback.pullback_forget lineComparison (preimage_supportPoint W hW).le 2)
    (unitThom (supportPoint W hW))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, unitThom_forget] at h
  exact h

/-- This calculation is on the original homogeneous cycle module. -/
theorem onCycles_pointThom (c : cyclesOfDegree ℚ (dimensionFunction ℂ) 0) :
    onCycles lineStructure (dimensionFunction ℂ) 0 2
      (absolute lineStructure (dimensionFunction ℂ) 0 2 pointThom) c =
      rationalDegree ℂ c • lineGenerator := by
  let e := (coefficients (dimensionFunction ℂ) 0).symm
  let a := onCycles lineStructure (dimensionFunction ℂ) 0 2
    (absolute lineStructure (dimensionFunction ℂ) 0 2 pointThom)
  let b := (rationalDegree ℂ).smulRight lineGenerator
  have he : a.comp e.toLinearMap = b.comp e.toLinearMap := by
    apply Finsupp.lhom_ext'
    intro W
    apply LinearMap.ext_ring
    have hw : e (Finsupp.single W 1) =
        ⟨fundamentalCycle ℚ W.val,
          fundamentalCycle_mem_cyclesOfDegree ℚ (dimensionFunction ℂ) 0 W.val W.property⟩ :=
      Subtype.ext (Finsupp.supportedEquivFinsupp_symm_single
        {Z | supportDegree (dimensionFunction ℂ) Z = 0} W 1)
    change a (e (Finsupp.single W 1)) = b (e (Finsupp.single W 1))
    unfold a
    rw [hw, onCycles_fundamentalCycle _ _ _ _ _ W.val W.property,
      absolute_pointThom]
    change lineGenerator = coefficientSum ℂ ℚ (Finsupp.single W.val 1) • lineGenerator
    rw [coefficientSum_single, one_smul]
  obtain ⟨v, rfl⟩ := e.surjective c
  exact LinearMap.congr_fun he v

/-- The connecting image on the complement of the actual support detects
exactly degree zero, including for a cycle with empty support. -/
theorem pointThom_residue_iff (c : cyclesOfDegree ℚ (dimensionFunction ℂ) 0) :
    (∃ b, SingularSupports.residue _ (cycleSupport lineStructure (dimensionFunction ℂ) 0 c) 1 b =
      weightedClass lineStructure (dimensionFunction ℂ) 0 2 pointThom c) ↔
      rationalDegree ℂ c = 0 := by
  rw [SingularSupports.exists_residue_iff, forget_weightedClass, onCycles_pointThom,
    smul_eq_zero, or_iff_left lineGenerator_ne_zero]

/-- Geometric principal degree zero gives the relative residues without
presupposing the existence of any cycle map on Chow. -/
theorem pointThom_hasResidues :
    HasResidues lineStructure (dimensionFunction ℂ) 0 1 pointThom := by
  intro d
  apply (pointThom_residue_iff _).mpr
  rw [divisor, rationalDegree_rationalize, integralDegree_principalRelation, Int.cast_zero]

/-- The independent descent agrees with the original projective-line realization. -/
theorem ofResidues_eq_canonicalCycleClass :
    ofResidues lineStructure (dimensionFunction ℂ) 0 1 pointThom pointThom_hasResidues =
      canonicalCycleClass := by
  apply OpenCycleClass.ext
  intro W hW
  rw [ofResidues_fundamentalClass]
  exact forget_pointThom W hW

end HodgeConjecture.ProjectiveLineProductBetti

end
