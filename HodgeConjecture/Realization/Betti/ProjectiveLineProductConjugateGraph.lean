module

public import HodgeConjecture.Realization.Betti.ProjectiveLineConjugation
public import HodgeConjecture.Realization.Betti.ProjectiveLineProductGraph
public import HodgeConjecture.Realization.Betti.ProjectiveLineProductRulingSupport
public import HodgeConjecture.Realization.Betti.SingularSupportsPullback
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The conjugation graph and the two rulings on P¹ × P¹

The diagonal and the graph of complex conjugation give sum and difference
coordinates on rational singular H². The second test agrees with evaluation
on the horizontal ruling minus the vertical one. On the diagonal kernel
it recovers the coefficient of that signed divisor, including its sign.
The comparison uses graph pullbacks, without a general duality axiom.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace HodgeConjecture.ProjectiveLineProductGraph

open CategoryTheory ProjectiveLineComplexPoints ProjectiveLineProductComplexPoints
open ProjectiveLineProductBetti ProjectiveLineProductSpanning ProjectiveLineBettiCohomology
open ProjectiveLineProductChow ProjectiveLineProductChowFiberRealization
open ProjectiveLineProductRulingSupport
open ProjectiveLineConjugation (pointMap)
open SingularCochains

@[simp] theorem degree_conj : degree pointMap = -1 := by
  rw [degree, ProjectiveLineConjugation.cohomologyPullback_conj, map_neg, h2Equiv_coverGenerator]

theorem test_diagonal (z : ProductH2) :
    test (𝟙 Line) z = (coordinateProbe z).1 + (coordinateProbe z).2 := by
  rw [test_eq, degree_id, one_mul]

theorem test_conj (z : ProductH2) :
    test pointMap z = (coordinateProbe z).1 - (coordinateProbe z).2 := by
  rw [test_eq, degree_conj, neg_one_mul, sub_eq_add_neg]

/-- The two continuous graphs jointly distinguish all rational H² classes. -/
theorem graph_tests_injective :
    Function.Injective (fun z : ProductH2 ↦ (test (𝟙 Line) z, test pointMap z)) := by
  intro z w h
  have hp := congrArg Prod.fst h
  have hm := congrArg Prod.snd h
  simp only [test_diagonal, test_conj] at hp hm
  apply coordinateProbe_injective
  have recover (a b : ℚ) : ((a + b + (a - b)) / 2, (a + b - (a - b)) / 2) = (a,b) := by
    apply Prod.ext <;> dsimp <;> ring
  exact (recover (coordinateProbe z).1 (coordinateProbe z).2).symm.trans (by rw [hp, hm, recover])

/-- H − V, where H has second coordinate zero and V has first coordinate zero. -/
def signedRulings : Chow :=
  secondZeroRationalChowClass ℂ - firstZeroRationalChowClass ℂ

theorem rulingClass_conj : rulingClass pointMap = signedRulings := by
  rw [rulingClass, degree_conj, neg_one_smul, add_comm, signedRulings, sub_eq_add_neg]

theorem test_conj_iff (c : Chow) :
    (∀ z, rulingTest c z = test pointMap z) ↔ c = signedRulings := by
  rw [rulingTest_iff, rulingClass_conj]

theorem realize_signedRulings :
    ordinaryChowCycleClass signedRulings = secondClass - firstClass := by
  rw [signedRulings, map_sub, ordinaryChowCycleClass_second, ordinaryChowCycleClass_first]

/-- The signed class pairs to −2 with the graph, fixing the normalization. -/
theorem signed_test : test pointMap (ordinaryChowCycleClass signedRulings) = -2 := by
  rw [realize_signedRulings, map_sub, test_first, test_second, degree_conj]
  norm_num

/-- Exact reconstruction from the conjugation graph on the kernel of the
diagonal restriction. -/
theorem diagonal_kernel_iff (z : ProductH2) :
    test (𝟙 Line) z = 0 ↔
      z = ordinaryChowCycleClass ((-test pointMap z / 2) • signedRulings) := by
  have h : test (𝟙 Line) (ordinaryChowCycleClass signedRulings) = 0 := by
    rw [realize_signedRulings, map_sub, test_first, test_second, degree_id, sub_self]
  rw [map_smul]
  constructor
  · intro hz
    apply graph_tests_injective
    apply Prod.ext
    · simp only [map_smul, hz, h, smul_zero]
    · simp only [map_smul, signed_test, smul_eq_mul]
      ring
  · intro hz
    rw [hz, map_smul, h, smul_zero]

/-- The same reconstruction in relative cohomology on the *union* of
the intersecting rulings, including uniqueness of the supported lift. -/
theorem diagonal_kernel_lift (z : ProductH2) (hz : test (𝟙 Line) z = 0)
    (γ : SingularSupports.Supported ProductSpace F 2) :
    SingularSupports.forget ProductSpace F 2 γ = z ↔
      γ = (-test pointMap z / 2) • (secondLift - firstLift) := by
  have he : SingularSupports.forget ProductSpace F 2
      ((-test pointMap z / 2) • (secondLift - firstLift)) = z := by
    rw [map_smul, map_sub, forget_secondLift, forget_firstLift]
    exact (by simpa only [map_smul, realize_signedRulings] using
      ((diagonal_kernel_iff z).mp hz).symm)
  exact ⟨fun h ↦ forget_bijective.1 (h.trans he.symm), fun h ↦ by rw [h, he]⟩

/-- Any map missing both rulings kills every degree-two class. -/
theorem pullback_zero_off_rulings {T : TopCat.{0}} (g : T ⟶ ProductSpace)
    (hg : g ⁻¹' F ⊆ ∅) (z : ProductH2) : cohomologyPullback g 2 z = 0 := by
  obtain ⟨γ, rfl⟩ := forget_bijective.2 z
  have h := LinearMap.congr_fun (SingularSupportsPullback.pullback_forget g hg 2) γ
  rw [LinearMap.comp_apply, SingularSupports.empty_eq_zero T 2
    (SingularSupportsPullback.pullback g hg 2 γ), map_zero] at h
  exact h.symm

/-- Products of affine coordinate circles, with arbitrary complex scales. -/
def circleProduct (r s : ℂ) : TopCat.of (Circle × Circle) ⟶ ProductSpace :=
  TopCat.ofHom ⟨fun x ↦ pointsHomeomorph.symm
    (canonicalHomeomorph (finite (r * (x.1 : ℂ))),
      canonicalHomeomorph (finite (s * (x.2 : ℂ)))),
    pointsHomeomorph.symm.continuous.comp
      ((canonicalHomeomorph.continuous.comp (continuous_finite.comp
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))).prodMk
       (canonicalHomeomorph.continuous.comp (continuous_finite.comp
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))))⟩

/-- All regular toric fibers in the standard affine coordinates are invisible
to restriction from H² of the ambient product. -/
theorem circleProduct_pullback_zero (r s : ℂ) (hr : r ≠ 0) (hs : s ≠ 0) (z : ProductH2) :
    cohomologyPullback (circleProduct r s) 2 z = 0 := by
  apply pullback_zero_off_rulings
  intro x hx
  let p := (canonicalHomeomorph (finite (r * (x.1 : ℂ))),
    canonicalHomeomorph (finite (s * (x.2 : ℂ))))
  change canonicalHomeomorph.symm (pointsHomeomorph (pointsHomeomorph.symm p)).1 = finite 0 ∨
    canonicalHomeomorph.symm (pointsHomeomorph (pointsHomeomorph.symm p)).2 = finite 0 at hx
  simp only [Homeomorph.apply_symm_apply, p, Homeomorph.symm_apply_apply,
    finite_injective.eq_iff] at hx
  exact hx.elim (fun h ↦ (mul_ne_zero hr x.1.coe_ne_zero h).elim)
    (fun h ↦ (mul_ne_zero hs x.2.coe_ne_zero h).elim)

end HodgeConjecture.ProjectiveLineProductGraph

end
