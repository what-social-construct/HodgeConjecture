module

public import HodgeConjecture.Realization.Etale.QuadricDiagonal
public import HodgeConjecture.Realization.Betti.QuadricDiagonal

/-!
# A ruling comparison between Betti and étale cohomology

Choose a degree-two étale class on the projective line. The two ruling
pullbacks then define a rational linear map out of the actual singular
cohomology of the product. This construction uses the Betti basis and
makes no claim of an Artin comparison isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricBettiEtale

open CategoryTheory ProjectiveLineProductBetti ProjectiveLineProductGraph
open ProjectiveLineProductSpanning QuadricDiagonalBetti QuadricReflection

variable (ℓ : ℕ) [Fact ℓ.Prime] (a : QuadricEtale.Line ℓ)

/-- Send the two Betti generators to the two pullbacks of the same étale class. -/
def comparison : ProductH2 →ₗ[ℚ] QuadricEtale.Surface ℓ :=
  (LinearMap.coprod (LinearMap.toSpanSingleton ℚ _ (QuadricEtale.first ℓ a))
    (LinearMap.toSpanSingleton ℚ _ (QuadricEtale.second ℓ a))).comp coordinateProbe

theorem comparison_apply (z : ProductH2) :
    comparison ℓ a z = (coordinateProbe z).1 • QuadricEtale.first ℓ a +
      (coordinateProbe z).2 • QuadricEtale.second ℓ a := rfl

@[simp]
theorem comparison_first : comparison ℓ a firstClass = QuadricEtale.first ℓ a := by
  rw [comparison_apply]
  simp [coordinateProbe]

@[simp]
theorem comparison_second : comparison ℓ a secondClass = QuadricEtale.second ℓ a := by
  rw [comparison_apply]
  simp [coordinateProbe]

theorem comparison_delta :
    comparison ℓ a delta = QuadricEtale.aVanishingCycle ℓ a := by
  rw [delta_eq, map_sub, comparison_second, comparison_first]
  rfl

theorem comparison_swap (z : ProductH2) :
    comparison ℓ a (swap z) = QuadricEtale.swap ℓ (comparison ℓ a z) := by
  obtain ⟨r, s, rfl⟩ := classes_span z
  simp only [map_add, map_rat_smul, swap_first, swap_second, comparison_first, comparison_second,
    QuadricEtale.swap_first, QuadricEtale.swap_second]

/-- Restriction to the fixed diagonal is compatible with the chosen line class. -/
theorem restrict_comparison (z : ProductH2) :
    QuadricEtale.restrict ℓ (comparison ℓ a z) = lineCoordinate (diagonalPullback z) • a := by
  rw [pullback_coordinate]
  obtain ⟨r, s, rfl⟩ := classes_span z
  simp only [map_add, map_rat_smul, comparison_first, comparison_second,
    QuadricEtale.restrict_first, QuadricEtale.restrict_second, test_first, test_second, degree_id,
    smul_eq_mul, mul_one, add_smul]

/-- The inverse image of the étale diagonal kernel is the actual Betti
specialization kernel for every nonzero choice of the line class. -/
theorem preimage_kernel (ha : a ≠ 0) :
    ((LinearMap.ker (QuadricEtale.restrict ℓ)).restrictScalars ℚ).comap (comparison ℓ a) =
      LinearMap.ker QuadricSpecialization.specialize := by
  rw [← pullback_kernel_specialize]
  ext z
  change QuadricEtale.restrict ℓ (comparison ℓ a z) = 0 ↔ diagonalPullback z = 0
  rw [restrict_comparison, smul_eq_zero, or_iff_left ha,
    map_eq_zero_iff _ lineCoordinate.injective]

end HodgeConjecture.QuadricBettiEtale
