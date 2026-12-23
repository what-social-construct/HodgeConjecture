module

public import HodgeConjecture.Realization.Betti.ProjectiveLineProductSwap
public import HodgeConjecture.Realization.Betti.ProjectiveLineSquareFiberGysin

/-!
# Ruling classes and the supported cohomology of a square fiber

Label the horizontal ruling by the principal square root and the
vertical ruling by its negative.
The corresponding point Gysin classes give an equivariant comparison
with the actual supported H² of each finite square fiber. The labels
coincide at zero, where the map retains the sum of the coefficients.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace HodgeConjecture.QuadricSquareFiber

open CategoryTheory ProjectiveLineComplexPoints ProjectiveLineBettiCohomology
open ProjectiveLineProductBetti ProjectiveLineProductSpanning ProjectiveLineProductGraph
open ProjectiveLineSquareFiber ProjectiveLineSquareFiberPullback
open ProjectiveLineFiniteSupportGysin SingularFiniteSupport

/-- Assign each projection class to the supported Gysin class of its labelled root.
The formula counts both labels even when their underlying point agrees. -/
def comparison (a : ℂ) : ProductH2 →ₗ[ℚ] SupportedFiber (finite a) 2 :=
  (supportedGysin (fiber (finite a))).comp
    ((LinearMap.coprod
      (LinearMap.toSpanSingleton ℚ _ (deltaClass (fiber (finite a)) (negativeRoot a)))
      (LinearMap.toSpanSingleton ℚ _ (deltaClass (fiber (finite a)) (positiveRoot a)))).comp
      coordinateProbe)

theorem comparison_apply (a : ℂ) (z : ProductH2) :
    comparison a z = supportedGysin (fiber (finite a))
      ((coordinateProbe z).1 • deltaClass (fiber (finite a)) (negativeRoot a) +
       (coordinateProbe z).2 • deltaClass (fiber (finite a)) (positiveRoot a)) := rfl

@[simp] theorem comparison_first (a : ℂ) :
    comparison a firstClass =
      supportedGysin (fiber (finite a)) (deltaClass (fiber (finite a)) (negativeRoot a)) := by
  simp [comparison_apply, coordinateProbe]

@[simp] theorem comparison_second (a : ℂ) :
    comparison a secondClass =
      supportedGysin (fiber (finite a)) (deltaClass (fiber (finite a)) (positiveRoot a)) := by
  simp [comparison_apply, coordinateProbe]

/-- The actual pullbacks by factor exchange and the deck transformation correspond. -/
theorem comparison_swap (a : ℂ) (z : ProductH2) :
    comparison a (swap z) = deckPull (finite a) 2 (comparison a z) := by
  have h : deckPermutation (finite a) (negativeRoot a) = positiveRoot a :=
    Subtype.ext (deck_negative_root a)
  obtain ⟨x, y, rfl⟩ := classes_span z
  simp only [map_add, map_smul, swap_first, swap_second, comparison_first, comparison_second,
    deck_delta_supported, deck_positiveRoot, h]

/-- Absolute Gysin sums the two contributions, exactly as restriction to the diagonal does. -/
theorem forget_comparison (a : ℂ) (z : ProductH2) :
    SingularSupports.forget Point (fiber (finite a) : Set Point) 2 (comparison a z) =
      test (𝟙 Line) z • coverGenerator := by
  change gysin (fiber (finite a))
    ((coordinateProbe z).1 • deltaClass (fiber (finite a)) (negativeRoot a) +
     (coordinateProbe z).2 • deltaClass (fiber (finite a)) (positiveRoot a)) = _
  rw [gysin_apply, test_diagonal, map_add, map_smul, map_smul, sumCoordinates_deltaClass,
    sumCoordinates_deltaClass, smul_eq_mul, smul_eq_mul, mul_one, mul_one]

/-- Read the actual local weights in the same order as the two projection classes. -/
def rootWeights (a : ℂ) (γ : SupportedFiber (finite a) 2) : ℚ × ℚ :=
  (localWeights (finite a) γ (negativeRoot a), localWeights (finite a) γ (positiveRoot a))

theorem rootWeights_injective (a : ℂ) : Function.Injective (rootWeights a) := by
  intro γ δ h
  have he : coefficients (finite a) γ = coefficients (finite a) δ := by
    apply (coordinates (fiber (finite a))).injective
    funext q
    rcases fiberPoint_cases a q with rfl | rfl
    · exact congrArg Prod.snd h
    · exact congrArg Prod.fst h
  rw [← gysin_coefficients (finite a) γ, he, gysin_coefficients]

theorem rootWeights_comparison (a : ℂ) (ha : a ≠ 0) (z : ProductH2) :
    rootWeights a (comparison a z) = coordinateProbe z := by
  classical
  have h : positiveRoot a ≠ negativeRoot a :=
    fun he ↦ roots_distinct ha (finite_injective (congrArg Subtype.val he))
  rw [rootWeights, comparison_apply, localWeights_supportedGysin, localWeights_supportedGysin]
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, coordinates_deltaClass,
    ite_true, ite_eq_right h, ite_eq_right h.symm, smul_eq_mul,
    mul_one, mul_zero, zero_add, add_zero]

/-- On regular fibers the inverse recovers the rulings from the two local weights. -/
def comparisonEquiv (a : ℂ) (ha : a ≠ 0) :
    ProductH2 ≃ₗ[ℚ] SupportedFiber (finite a) 2 where
  toLinearMap := comparison a
  invFun γ := coordinateSection (rootWeights a γ)
  left_inv z := coordinateProbe_injective
    ((coordinateProbe_section _).trans (rootWeights_comparison a ha z))
  right_inv γ := rootWeights_injective a
    ((rootWeights_comparison a ha _).trans (coordinateProbe_section (rootWeights a γ)))

@[simp] theorem comparisonEquiv_apply (a : ℂ) (ha : a ≠ 0) (z : ProductH2) :
    comparisonEquiv a ha z = comparison a z := rfl

/-- The total class gives the original supported pullback of the point Thom unit. -/
theorem comparison_total (a : ℂ) :
    comparison a (firstClass + secondClass) = pulledThom (finite a) := by
  have h : SingularSupports.forget Point (fiber (finite a) : Set Point) 2
      (comparison a (firstClass + secondClass)) = (2 : ℚ) • coverGenerator := by
    rw [forget_comparison, map_add, test_first, test_second, degree_id, one_add_one_eq_two]
  by_cases ha : a = 0
  · subst a
    apply ProjectiveLineSquareFiberGysin.singletonFiber_forget_injective _ fiber_zero
    exact h.trans (pulledThom_forget _).symm
  · rw [unramified_pullback_unit a ha]
    apply regular_rigidity ha _ _ h
    rw [← comparison_swap, map_add, swap_first, swap_second, add_comm]

/-- At zero the labels coalesce and both coefficients contribute at the same point. -/
theorem comparison_zero_apply (z : ProductH2) :
    comparison 0 z = test (𝟙 Line) z •
      supportedGysin (fiber (finite 0)) (deltaClass (fiber (finite 0)) (positiveRoot 0)) := by
  have h : negativeRoot 0 = positiveRoot 0 := by
    apply Subtype.ext
    change finite (-Complex.sqrt 0) = finite (Complex.sqrt 0)
    rw [Complex.sqrt_zero, neg_zero]
  rw [comparison_apply, h, ← add_smul, map_smul, test_diagonal]

theorem comparison_zero_iff (z : ProductH2) :
    comparison 0 z = 0 ↔ test (𝟙 Line) z = 0 := by
  rw [← (ProjectiveLineSquareFiberGysin.singletonFiber_forget_injective _ fiber_zero).eq_iff,
    map_zero, forget_comparison, smul_eq_zero, or_iff_left coverGenerator_ne_zero]

theorem comparison_zero_signed : comparison 0 (secondClass - firstClass) = 0 := by
  rw [comparison_zero_iff, map_sub, test_second, test_first, degree_id, sub_self]

theorem comparison_zero_total :
    comparison 0 (firstClass + secondClass) = (2 : ℚ) •
      supportedGysin (fiber (finite 0)) (deltaClass (fiber (finite 0)) (positiveRoot 0)) := by
  rw [comparison_zero_apply, map_add, test_first, test_second, degree_id, one_add_one_eq_two]

end HodgeConjecture.QuadricSquareFiber

end
