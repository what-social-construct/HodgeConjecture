module

public import HodgeConjecture.Realization.Betti.QuadricComparison
public import HodgeConjecture.Realization.Betti.QuadricLines
public import HodgeConjecture.Realization.Betti.QuadricSmoothing
public import HodgeConjecture.Realization.Betti.QuadricTransport
import Mathlib.Tactic.Module

/-!
# The vanishing cycle of the projective quadric degeneration

The radial family and the loop of Segre identifications start in the same
chart. The resulting specialization kernel on rational singular homology
is realized by the signed difference of the distinguished lines. Graph
restriction recovers its unique Chow and supported representatives.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace HodgeConjecture.QuadricVanishingCycle

open CategoryTheory ProjectiveLineProductBetti ProjectiveLineProductGraph
open ProjectiveLineProductChowFiberRealization ProjectiveLineProductRulingSupport
open ProjectiveLineConjugation (pointMap)
open QuadricLines QuadricRulings QuadricTransport QuadricSmoothing QuadricMonodromy
open QuadricRulingHomology QuadricReflection QuadricSpecialization
open SingularHomologyEvaluation

/-- Agreement of the two continuous families at the base fiber. -/
theorem common_chart (x : ProductSpace) :
    (loopChart 0 x).val = (family 1 x).val := by
  have h (s : ℂ) (hs : s ≠ 0) (he : s = 1) :
      (chart s hs x).val = (family 1 x).val := by
    subst s
    rw [chart_val]
    exact (family_one_iff (vector_ne_zero 1 hs x) x).mpr (vector_represents 1 hs x)
  exact h _ _ lift_zero

theorem return_chart (x : ProductSpace) :
    (loopChart 1 x).val = (family 1 (monodromyMap x)).val :=
  (loopChart_endpoint x).trans (common_chart _)

/-- In the base fiber the shrinking sphere and the difference of the
two lines through the fixed point represent the same singular cycle class. -/
theorem geometric_difference :
    graphCycle pointMap = push horizontalMap 2 lineCycle - push verticalMap 2 lineCycle := by
  rw [push_horizontalMap, push_verticalMap]
  exact vanishingCycle_eq

theorem geometric_kernel :
    LinearMap.ker sp =
      Submodule.span ℚ {push horizontalMap 2 lineCycle - push verticalMap 2 lineCycle} := by
  rw [← geometric_difference]
  exact sp_kernel

/-- Reconstruct the lost component of an arbitrary homology class. -/
theorem recover (x : SmoothH2) :
    InvolutionSplitting.sign T x =
      (-evaluation ProductSpace 2 delta x / 2) • vanishingCycle := by
  rw [InvolutionSplitting.sign_apply, homology_reflection]
  module

/-- Characterize the entire kernel by an ordinary Chow representative. -/
theorem chow_iff (z : ProductH2) :
    sp (rulings z) = 0 ↔
      z = ordinaryChowCycleClass ((-test pointMap z / 2) • signedRulings) :=
  (specialize_zero_iff z).trans (diagonal_kernel_iff z)

theorem chow_unique (z : ProductH2) (hz : sp (rulings z) = 0) (c : Chow) :
    ordinaryChowCycleClass c = z ↔ c = (-test pointMap z / 2) • signedRulings := by
  rw [← ordinaryChowCycleClass_injective.eq_iff (a := c)
    (b := (-test pointMap z / 2) • signedRulings), ← (chow_iff z).mp hz]

theorem supported_unique (z : ProductH2) (hz : sp (rulings z) = 0)
    (γ : SingularSupports.Supported ProductSpace F 2) :
    SingularSupports.forget ProductSpace F 2 γ = z ↔
      γ = (-test pointMap z / 2) • (secondLift - firstLift) :=
  diagonal_kernel_lift z ((specialize_zero_iff z).mp hz) γ

/-- The two tests have complementary roles. On the kernel, the graph
test separates all classes, although the diagonal test vanishes. -/
theorem graph_detects {z w : ProductH2} (hz : sp (rulings z) = 0)
    (hw : sp (rulings w) = 0) : test pointMap z = test pointMap w ↔ z = w := by
  refine ⟨fun h ↦ graph_tests_injective (Prod.ext ?_ h), congrArg _⟩
  exact ((specialize_zero_iff z).mp hz).trans ((specialize_zero_iff w).mp hw).symm

end HodgeConjecture.QuadricVanishingCycle

end
