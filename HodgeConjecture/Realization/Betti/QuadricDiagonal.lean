module

public import HodgeConjecture.Geometry.QuadricFixedDiagonal
public import HodgeConjecture.Realization.Betti.QuadricVanishingCycle

/-!
# The fixed diagonal and the vanishing line in Betti cohomology

On complex points the fixed scheme of exchange is the graph of the identity.
Its pullback on H² detects the sum of the ruling coordinates. Its kernel
is the same signed line seen by homological specialization to the cone
and by the supported comparison at the colliding fiber of the square map.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricDiagonalBetti

open AlgebraicGeometry CategoryTheory SingularCochains
open ProjectiveLineComplexPoints ProjectiveLineProductComplexPoints ProjectiveLineBettiCohomology
open ProjectiveLineProductGraph ProjectiveLineProductBetti ProjectiveLineProductSpanning
open QuadricFixedDiagonal QuadricReflection QuadricRulingHomology QuadricSpecialization

/-- The actual scheme restriction, with values in canonical projective-line cohomology. -/
def diagonalPullback : ProductH2 →ₗ[ℚ] LineH2 :=
  (SchemeBetti.pullback (diagonal ℂ) (diagonal_over ℂ) 2).hom

/-- The graph used for the diagonal test is the scheme diagonal on complex points. -/
theorem graph_id :
    graph (𝟙 Line) =
      TopCat.ofHom ⟨canonicalHomeomorph, canonicalHomeomorph.continuous⟩ ≫
        SchemeBetti.map (diagonal ℂ) (diagonal_over ℂ) := by
  ext x : 1
  apply pointsHomeomorph.injective
  change pointsHomeomorph
    (pointsHomeomorph.symm (canonicalHomeomorph x, canonicalHomeomorph x)) = _
  rw [Homeomorph.apply_symm_apply]
  apply Prod.ext
  · change canonicalHomeomorph x =
      (SchemeBetti.map (diagonal ℂ) (diagonal_over ℂ) ≫
        SchemeBetti.map (projectiveLineProductFst ℂ)
          (projectiveLineProductFst_comp_structureMorphism ℂ)) (canonicalHomeomorph x)
    rw [← SchemeBetti.map_comp]
    simp only [diagonal_fst, SchemeBetti.map_id]
    rfl
  · change canonicalHomeomorph x =
      (SchemeBetti.map (diagonal ℂ) (diagonal_over ℂ) ≫
        SchemeBetti.map (projectiveLineProductSnd ℂ)
          (projectiveLineProductSnd_comp_structureMorphism ℂ)) (canonicalHomeomorph x)
    rw [← SchemeBetti.map_comp]
    simp only [diagonal_snd, SchemeBetti.map_id]
    rfl

theorem pullback_coordinate (z : ProductH2) :
    lineCoordinate (diagonalPullback z) = test (𝟙 Line) z := by
  rw [test, graph_id, cohomologyPullback_comp]
  rfl

theorem pullback_kernel_test :
    LinearMap.ker diagonalPullback = LinearMap.ker (test (𝟙 Line)) := by
  ext z
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ← pullback_coordinate, map_eq_zero_iff _ lineCoordinate.injective]

theorem range_difference :
    LinearMap.range (swap - 1 : Module.End ℚ ProductH2) = LinearMap.ker diagonalPullback := by
  rw [pullback_kernel_test, diagonal_kernel.1, ← neg_sub, LinearMap.range_neg]

theorem pullback_kernel_delta :
    LinearMap.ker diagonalPullback = Submodule.span ℚ {delta} :=
  pullback_kernel_test.trans diagonal_kernel.2.2

theorem pullback_kernel_specialize :
    LinearMap.ker diagonalPullback = LinearMap.ker specialize :=
  pullback_kernel_delta.trans specialize_kernel.symm

theorem pullback_kernel_collision :
    LinearMap.ker diagonalPullback = LinearMap.ker (QuadricSquareFiber.comparison 0) := by
  rw [pullback_kernel_specialize]
  ext z
  exact square_comparison z

theorem difference_first : (swap - 1 : Module.End ℚ ProductH2) firstClass = delta := by
  rw [LinearMap.sub_apply, Module.End.one_apply, swap_first, delta_eq]

theorem difference_first_ne_zero : (swap - 1 : Module.End ℚ ProductH2) firstClass ≠ 0 :=
  difference_first ▸ delta_ne_zero

/-- The first ruling produces the class of the shrinking sphere. -/
theorem rulings_difference_first :
    rulings ((swap - 1 : Module.End ℚ ProductH2) firstClass) = vanishingCycle := by
  rw [difference_first, rulings_delta]

end HodgeConjecture.QuadricDiagonalBetti
