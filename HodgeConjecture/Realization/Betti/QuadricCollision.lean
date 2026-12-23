module

public import HodgeConjecture.Realization.Betti.QuadricReflection
public import HodgeConjecture.Realization.Betti.Examples.SplitCorrespondenceAction
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-!
# Two distinct operations on the two-sheet collision

The off-diagonal pair cycle acts by a transposition under convolution.
Under local intersection it selects the unequal pairs. We compare both
operations with graph tests, recording the different carriers explicitly.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.QuadricCollision

open CategoryTheory SplitZeroCycles SplitChowCorrespondence
open ProjectiveLineProductBetti ProjectiveLineProductGraph ProjectiveLineProductSpanning
open ProjectiveLineConjugation (pointMap)
open QuadricReflection InvolutionSplitting

abbrev Pairs := EndAlgebra ℂ Bool

/-- The pushforward of the two-sheet scheme by the transposition graph. -/
def off : Pairs := ofSplitSpan ℂ Bool id Bool.not

theorem off_entries (i j : Bool) :
    matrixAlgEquiv ℂ Bool off j i = if i = j then 0 else 1 := by
  rw [off, matrixAlgEquiv_ofSplitSpan, FiniteSpanMatrix.matrix_apply]
  cases i <;> cases j <;> simp

theorem off_square : off * off = 1 := by
  apply (matrixAlgEquiv ℂ Bool).injective
  rw [map_mul, map_one]
  ext j i
  rw [Matrix.mul_apply]
  cases i <;> cases j <;> simp [off_entries, -matrixAlgEquiv_apply]

theorem off_ne_one : off ≠ 1 := by
  intro h
  have e := off_entries true true
  rw [h, map_one, Matrix.one_apply] at e
  simp at e

/-- Convolution projector on the sign representation. -/
def anti : Pairs := (1 / 2 : ℚ) • (1 - off)

theorem anti_idempotent : IsIdempotentElem anti := by
  change anti * anti = anti
  rw [anti, smul_mul_assoc, mul_smul_comm, sub_mul, one_mul,
    mul_sub, mul_one, off_square]
  module

/-- Coordinatewise selection by the actual diagonal cycle. -/
def select (c : Pairs) : Pairs :=
  chowIntersection ℂ ℚ (diagonal ℂ) (c : Correspondence ℂ Bool Bool)

theorem select_entries (c : Pairs) (i j : Bool) :
    matrixAlgEquiv ℂ Bool (select c) j i =
      (if i = j then (1 : ℚ) else 0) * matrixAlgEquiv ℂ Bool c j i := by
  have hd : matrixCoordinates ℂ Bool Bool (diagonal ℂ) = 1 := matrixCoordinates_diagonal ℂ
  change chowCoordinates ℂ _ ℚ (chowIntersection ℂ ℚ _ _) (i,j) = _
  erw [chowCoordinates_intersection]
  change matrixCoordinates ℂ Bool Bool (diagonal ℂ) j i * _ = _
  rw [hd, Matrix.one_apply]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h.symm]
    rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    rfl

theorem select_idempotent (c : Pairs) : select (select c) = select c := by
  apply (matrixAlgEquiv ℂ Bool).injective
  ext j i
  rw [select_entries, select_entries]
  split <;> simp

theorem select_off : select off = 0 := by
  apply (matrixAlgEquiv ℂ Bool).injective
  rw [map_zero]
  ext j i
  rw [select_entries, off_entries]
  split <;> simp

theorem off_intersection :
    chowIntersection ℂ ℚ (off : Correspondence ℂ Bool Bool) off = off := by
  apply (matrixAlgEquiv ℂ Bool).injective
  ext j i
  change chowCoordinates ℂ _ ℚ (chowIntersection ℂ ℚ _ _) (i,j) = _
  erw [chowCoordinates_intersection]
  change matrixAlgEquiv ℂ Bool off j i * matrixAlgEquiv ℂ Bool off j i = _
  rw [off_entries]
  split <;> simp

/-- On the split H⁰, geometric pull–cup–transfer exchanges the two
coordinates. The first label is the vertical ruling. -/
theorem off_action (h : SplitBetti.Cohomology Bool) (i : Bool) :
    SplitBetti.coordinates Bool (SplitBetti.realization Bool off h) i =
      SplitBetti.coordinates Bool h (!i) := by
  erw [SplitBetti.realization_apply, SplitBetti.coordinates_action]
  change (matrixAlgEquiv ℂ Bool off).mulVec _ i = _
  rw [off, matrixAlgEquiv_ofSplitSpan, FiniteSpanMatrix.matrix_mulVec]
  cases i <;> simp

def sheetClasses : SplitBetti.Cohomology Bool →ₗ[ℚ] ProductH2 :=
  coordinateSection.comp ((LinearMap.proj false).prod (LinearMap.proj true) |>.comp
    (SplitBetti.coordinates Bool).toLinearMap)

theorem sheetClasses_apply (h : SplitBetti.Cohomology Bool) :
    sheetClasses h = SplitBetti.coordinates Bool h false • firstClass +
      SplitBetti.coordinates Bool h true • secondClass := rfl

theorem sheetClasses_bijective : Function.Bijective sheetClasses := by
  constructor
  · intro h k e
    have h' := congrArg coordinateProbe e
    change coordinateProbe (coordinateSection (SplitBetti.coordinates Bool h false,
      SplitBetti.coordinates Bool h true)) = coordinateProbe (coordinateSection
        (SplitBetti.coordinates Bool k false, SplitBetti.coordinates Bool k true)) at h'
    rw [coordinateProbe_section, coordinateProbe_section] at h'
    apply (SplitBetti.coordinates Bool).injective
    funext i
    cases i
    · exact congrArg Prod.fst h'
    · exact congrArg Prod.snd h'
  · intro z
    obtain ⟨a,b,rfl⟩ := classes_span z
    obtain ⟨h, h'⟩ := (SplitBetti.coordinates Bool).surjective (fun i ↦ if i then b else a)
    exact ⟨h, by rw [sheetClasses_apply, h']; rfl⟩

theorem off_square_commutes (h : SplitBetti.Cohomology Bool) :
    sheetClasses (SplitBetti.realization Bool off h) = swap (sheetClasses h) := by
  rw [sheetClasses_apply, off_action, off_action, sheetClasses_apply, map_add, map_smul,
    map_smul, swap_first, swap_second, add_comm]
  rfl

theorem convolution_comparison (h : SplitBetti.Cohomology Bool) :
    sheetClasses (SplitBetti.realization Bool anti h) = sign swap (sheetClasses h) := by
  rw [anti, map_smul, map_sub, map_one, LinearMap.smul_apply, LinearMap.sub_apply,
    Module.End.one_apply, map_smul, map_sub, off_square_commutes, InvolutionSplitting.sign_apply]

/-- The diagonal pairs both record the invariant test. Reversing an
unequal pair reverses the orientation of the conjugation graph test. -/
def pairTests (z : ProductH2) : Pairs :=
  (matrixAlgEquiv ℂ Bool).symm (Matrix.of fun j i ↦ if i = j then test (𝟙 Line) z
    else if i then -test pointMap z else test pointMap z)

theorem pairTests_entries (z : ProductH2) (i j : Bool) :
    matrixAlgEquiv ℂ Bool (pairTests z) j i =
      if i = j then test (𝟙 Line) z else if i then -test pointMap z else test pointMap z := by
  rw [pairTests, AlgEquiv.apply_symm_apply]
  rfl

theorem pairTests_injective : Function.Injective pairTests := by
  intro z w h
  apply graph_tests_injective
  have h' := congrArg (matrixAlgEquiv ℂ Bool) h
  exact Prod.ext
    (by simpa only [pairTests_entries, ite_true] using
      congrArg (fun A ↦ A false false) h')
    (by simpa [pairTests_entries, -matrixAlgEquiv_apply] using
      congrArg (fun A ↦ A true false) h')

/-- The diagonal selector restricts on the image of these tests to the
invariant projection. This is a comparison of two distinct operators. -/
theorem selector_comparison (z : ProductH2) :
    select (pairTests z) = pairTests (average swap z) := by
  have hd : test (𝟙 Line) (swap z) = test (𝟙 Line) z := by
    rw [reflection, map_add, map_smul, delta_eq]
    simp
  have hc : test pointMap (swap z) = -test pointMap z := by
    rw [reflection, map_add, map_smul, delta_pairing, smul_eq_mul]
    ring
  apply (matrixAlgEquiv ℂ Bool).injective
  ext j i
  rw [select_entries, pairTests_entries, pairTests_entries, average_apply]
  simp only [map_smul, map_add, hd, hc, smul_eq_mul]
  split <;> simp
  ring

theorem residual_comparison (z : ProductH2) :
    pairTests z - select (pairTests z) = pairTests (sign swap z) := by
  rw [selector_comparison]
  have e := LinearMap.congr_fun (InvolutionSplitting.sum swap) z
  change average swap z + sign swap z = z at e
  apply (matrixAlgEquiv ℂ Bool).injective
  rw [map_sub]
  ext j i
  rw [Matrix.sub_apply, pairTests_entries, pairTests_entries, pairTests_entries]
  conv_lhs => lhs; rw [← e]
  simp only [map_add]
  split_ifs <;> abel

end HodgeConjecture.QuadricCollision

end
