module

public import HodgeConjecture.Realization.AmbientCycleClass
public import HodgeConjecture.Realization.Betti.Residue

@[expose] public section

/-!
# The residue test on the actual principal cycles

Extend each relative fundamental class to the union of the supports
appearing with nonzero coefficient. In positive degree the resulting
weighted sum for a principal divisor must be the connecting image of a
class on the complement. It need not vanish in supported cohomology.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory SchemeCycles OpenCycleClass

namespace AmbientCycleClass

open SingularSupports

variable {Y : Scheme.{0}} (p : Y ⟶ Spec (.of ℂ)) (δ : DimensionFunction Y) (n : ℤ)

/-- The actual complex carrier of the cycle, including the empty union for zero. -/
def cycleSupport (c : cyclesOfDegree ℚ δ n) : Set (Scheme.ComplexPoints p) :=
  ⋃ W : ↥(coefficients δ n c).support, complexSupport p W.val.val

theorem isClosed_cycleSupport (c : cyclesOfDegree ℚ δ n) : IsClosed (cycleSupport p δ n c) :=
  isClosed_iUnion_of_finite fun W ↦ isClosed_complexSupport p W.val.val

/-- Relative orientations are given separately on the degree-n generators.
There is no map on Chow groups or linearity assumption in this input. -/
abbrev Representatives (m : ℕ) :=
  ∀ W : IntegralClosedSubscheme Y, supportDegree δ W = n → Supported _ (complexSupport p W) m

section Weighted

variable (m : ℕ) (τ : Representatives p δ n m)

def absolute (W : IntegralClosedSubscheme Y) (hW : supportDegree δ W = n) :
    SchemeBetti.Cohomology p m :=
  forget _ (complexSupport p W) m (τ W hW)

/-- This sum uses the genuine support extensions and allows overlapping supports. -/
def weightedClass (c : cyclesOfDegree ℚ δ n) : Supported _ (cycleSupport p δ n c) m :=
  ∑ W : ↥(coefficients δ n c).support,
    coefficients δ n c W.val • extension _
      (Set.subset_iUnion (fun Z : ↥(coefficients δ n c).support ↦ complexSupport p Z.val.val) W)
      m (τ W.val.val W.val.property)

theorem forget_weightedClass (c : cyclesOfDegree ℚ δ n) :
    forget _ (cycleSupport p δ n c) m (weightedClass p δ n m τ c) =
      onCycles p δ n m (absolute p δ n m τ) c := by
  rw [weightedClass, map_sum, onCycles, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.sum_subtype (coefficients δ n c).support (fun _ ↦ Iff.rfl)]
  apply Finset.sum_congr rfl
  intro W _
  rw [map_smul]
  exact congrArg (fun z ↦ coefficients δ n c W.val • z)
    (LinearMap.congr_fun (extension_forget _
      (Set.subset_iUnion (fun Z : ↥(coefficients δ n c).support ↦ complexSupport p Z.val.val) W)
      m) (τ W.val.val W.val.property))

end Weighted

variable [IsNoetherian Y] (k : ℕ) (τ : Representatives p δ n (k + 1))

/-- The same actual rationalized ambient principal divisor as in the Chow quotient. -/
abbrev divisor (d : PrincipalRelationData δ n) : cyclesOfDegree ℚ δ n :=
  cyclesOfDegreeRationalize δ n (principalRelation δ n d)

/-- A complement class for each rational function on each degree-(n+1) carrier. -/
def HasResidues : Prop :=
  ∀ d : PrincipalRelationData δ n, ∃ b,
    residue _ (cycleSupport p δ n (divisor δ n d)) k b =
      weightedClass p δ n (k + 1) τ (divisor δ n d)

theorem hasResidues_iff_killsPrincipal :
    HasResidues p δ n k τ ↔ KillsPrincipal p δ n (k + 1) (absolute p δ n (k + 1) τ) := by
  unfold HasResidues KillsPrincipal
  apply forall_congr'
  intro d
  rw [exists_residue_iff, forget_weightedClass]

/-- Necessity as well as sufficiency for these particular orientations. -/
theorem hasResidues_iff :
    HasResidues p δ n k τ ↔
      ∃! L : RationalChowGroup δ n →ₗ[ℚ] SchemeBetti.Cohomology p (k + 1),
        ∀ W hW, L (fundamentalClass δ n W hW) = absolute p δ n (k + 1) τ W hW :=
  (hasResidues_iff_killsPrincipal p δ n k τ).trans (killsPrincipal_iff p δ n _ _)

/-- Construction on the original quotient from supported generators and residues. -/
def ofResidues (h : HasResidues p δ n k τ) :
    RationalChowGroup δ n →ₗ[ℚ] SchemeBetti.Cohomology p (k + 1) :=
  ofGenerators p δ n _ _ ((hasResidues_iff_killsPrincipal p δ n k τ).mp h)

theorem ofResidues_fundamentalClass (h : HasResidues p δ n k τ) (W : IntegralClosedSubscheme Y)
    (hW : supportDegree δ W = n) :
    ofResidues p δ n k τ h (fundamentalClass δ n W hW) = absolute p δ n (k + 1) τ W hW :=
  ofGenerators_fundamentalClass p δ n _ _ _ W hW

theorem ofResidues_respectsSupports (h : HasResidues p δ n k τ) :
    RespectsSupports p δ n (k + 1) (ofResidues p δ n k τ h) :=
  fun W hW ↦ ⟨τ W hW, (ofResidues_fundamentalClass p δ n k τ h W hW).symm⟩

/-- The original weighted relative sum lifts the class of *any* representative. -/
theorem ofResidues_apply (h : HasResidues p δ n k τ) (c : cyclesOfDegree ℚ δ n) :
    ofResidues p δ n k τ h (rationalClassMap δ n c) =
      forget _ (cycleSupport p δ n c) (k + 1) (weightedClass p δ n (k + 1) τ c) :=
  (forget_weightedClass p δ n (k + 1) τ c).symm

/-- The construction exhausts precisely the supported maps. This does
not identify different relative lifts of the same absolute classes. -/
theorem supported_iff_ofResidues (L : RationalChowGroup δ n →ₗ[ℚ]
    SchemeBetti.Cohomology p (k + 1)) :
    RespectsSupports p δ n (k + 1) L ↔
      ∃ (t : Representatives p δ n (k + 1)) (h : HasResidues p δ n k t),
        ofResidues p δ n k t h = L := by
  constructor
  · intro hL
    let t : Representatives p δ n (k + 1) := fun W hW ↦ (hL W hW).choose
    have ht : ∀ W hW, L (fundamentalClass δ n W hW) = absolute p δ n (k + 1) t W hW :=
      fun W hW ↦ (hL W hW).choose_spec.symm
    have h : HasResidues p δ n k t := by
      apply (hasResidues_iff p δ n k t).mpr
      exact ⟨L, ht, fun _ hb ↦ OpenCycleClass.ext δ n fun W hW ↦
        (hb W hW).trans (ht W hW).symm⟩
    exact ⟨t, h, OpenCycleClass.ext δ n fun W hW ↦
      (ofResidues_fundamentalClass p δ n k t h W hW).trans (ht W hW).symm⟩
  · rintro ⟨t, h, rfl⟩
    exact ofResidues_respectsSupports p δ n k t h

end AmbientCycleClass

end HodgeConjecture

end
