module

public import HodgeConjecture.Realization.Betti.ProjectiveLineProductChowFiberRealization

/-!
# Restricting degree-two classes to a continuous graph on the product of lines

A graph tests the two projection classes with coefficients 1 and the degree
of the second projection. The same test on every class is obtained by adding
the two algebraic ruling restrictions with those weights. We use the actual
singular pullbacks and the ordinary rational Chow quotient of this product.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace HodgeConjecture.ProjectiveLineProductGraph

open CategoryTheory ProjectiveLineComplexPoints ProjectiveLineProductComplexPoints
open ProjectiveLineProductBetti ProjectiveLineProductSpanning ProjectiveLineBettiCohomology
open ProjectiveLineProductChow ProjectiveLineProductChowFiberRealization
open ProjectiveLineProductFiberSupportedClass (firstMap secondMap)
open SingularCochains

abbrev Line := TopCat.of Point
abbrev Chow := ProjectiveLineProductFiberChowBettiData.RationalChow

/-- The graph in the analytic topology of the actual scheme product. -/
def graph (f : Line ⟶ Line) : Line ⟶ ProductSpace :=
  TopCat.ofHom ⟨fun x ↦ pointsHomeomorph.symm
    (canonicalHomeomorph x, canonicalHomeomorph (f x)),
    pointsHomeomorph.symm.continuous.comp
      (canonicalHomeomorph.continuous.prodMk
        (canonicalHomeomorph.continuous.comp f.hom.continuous))⟩

theorem graph_first (f : Line ⟶ Line) : graph f ≫ firstMap = 𝟙 Line := by
  ext x : 1
  change canonicalHomeomorph.symm (pointsHomeomorph (pointsHomeomorph.symm
    (canonicalHomeomorph x, canonicalHomeomorph (f x)))).1 = x
  rw [Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]

theorem graph_second (f : Line ⟶ Line) : graph f ≫ secondMap = f := by
  ext x : 1
  change canonicalHomeomorph.symm (pointsHomeomorph (pointsHomeomorph.symm
    (canonicalHomeomorph x, canonicalHomeomorph (f x)))).2 = f x
  rw [Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]

/-- Rational degree computed using the original affine-cover generator. -/
def degree (f : Line ⟶ Line) : ℚ :=
  h2Equiv (cohomologyPullback f 2 coverGenerator)

/-- Restrict to the graph and take the rational H² coordinate. -/
def test (f : Line ⟶ Line) : ProductH2 →ₗ[ℚ] ℚ :=
  h2Equiv.toLinearMap.comp (cohomologyPullback (graph f) 2).hom

private theorem firstClass_eq :
    firstClass = cohomologyPullback firstMap 2 coverGenerator := by
  rw [ProjectiveLineProductFiberSupportedClass.firstMap, cohomologyPullback_comp]
  rfl

private theorem secondClass_eq :
    secondClass = cohomologyPullback secondMap 2 coverGenerator := by
  rw [ProjectiveLineProductFiberSupportedClass.secondMap, cohomologyPullback_comp]
  rfl

@[simp] theorem test_first (f : Line ⟶ Line) : test f firstClass = 1 := by
  rw [firstClass_eq]
  change h2Equiv ((cohomologyPullback firstMap 2 ≫ cohomologyPullback (graph f) 2)
    coverGenerator) = 1
  rw [← cohomologyPullback_comp, graph_first, cohomologyPullback_id]
  exact h2Equiv_coverGenerator

@[simp] theorem test_second (f : Line ⟶ Line) : test f secondClass = degree f := by
  rw [secondClass_eq]
  change h2Equiv ((cohomologyPullback secondMap 2 ≫ cohomologyPullback (graph f) 2)
    coverGenerator) = _
  rw [← cohomologyPullback_comp, graph_second]
  rfl

@[simp] theorem degree_id : degree (𝟙 Line) = 1 := by
  rw [degree, cohomologyPullback_id]
  exact h2Equiv_coverGenerator

/-- The restrictions along the two algebraic rulings, in the order
`P¹ × {0}`, `{0} × P¹`, reproduce the graph test on every class. -/
theorem test_eq (f : Line ⟶ Line) (z : ProductH2) :
    test f z = (coordinateProbe z).1 + degree f * (coordinateProbe z).2 := by
  obtain ⟨ab, rfl⟩ := coordinateSection_surjective z
  rw [coordinateProbe_section]
  simp [coordinateSection, mul_comm]

/-- With first-coordinate zero fiber V and second-coordinate zero fiber H,
the divisor dV + H has exactly the coefficients read off the graph. -/
def rulingClass (f : Line ⟶ Line) : Chow :=
  degree f • firstZeroRationalChowClass ℂ + secondZeroRationalChowClass ℂ

theorem realize_rulingClass (f : Line ⟶ Line) :
    ordinaryChowCycleClass (rulingClass f) = degree f • firstClass + secondClass := by
  rw [rulingClass, map_add, map_smul, ordinaryChowCycleClass_first,
    ordinaryChowCycleClass_second]

/-- Evaluate on the two ruling curves using the coordinates of a divisor
in ordinary Chow. The first-coordinate fiber varies in the second factor. -/
def rulingTest (c : Chow) (z : ProductH2) : ℚ :=
  let ab := (fiberChowEquiv fiberChowSection_injective).symm c
  ab.1 * (coordinateProbe z).2 + ab.2 * (coordinateProbe z).1

theorem rulingTest_section (ab : ℚ × ℚ) (z : ProductH2) :
    rulingTest (fiberChowSection ab) z =
      ab.1 * (coordinateProbe z).2 + ab.2 * (coordinateProbe z).1 := by
  let e := fiberChowEquiv fiberChowSection_injective
  change (e.symm (e ab)).1 * _ + (e.symm (e ab)).2 * _ = _
  rw [LinearEquiv.symm_apply_apply]

/-- The graph determines a unique ordinary rational Chow class by equality
of all degree-two tests. No smoothness or algebraicity of f is required. -/
theorem rulingTest_iff (f : Line ⟶ Line) (c : Chow) :
    (∀ z, rulingTest c z = test f z) ↔ c = rulingClass f := by
  have hs : rulingClass f = fiberChowSection (degree f, 1) := by
    simp [fiberChowSection, rulingClass]
  rw [hs]
  constructor
  · obtain ⟨⟨a,b⟩, rfl⟩ := fiberChowSection_surjective c
    intro h
    have ha := h secondClass
    have hb := h firstClass
    simp [rulingTest_section, coordinateProbe] at ha hb
    rw [ha, hb]
  · rintro rfl z
    rw [rulingTest_section, test_eq]
    simp [add_comm]

end HodgeConjecture.ProjectiveLineProductGraph

end
