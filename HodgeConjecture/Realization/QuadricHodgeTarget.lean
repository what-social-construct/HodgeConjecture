module

public import HodgeConjecture.Geometry.ProjectiveLineSmooth
public import HodgeConjecture.Realization.Betti.QuadricCoverage
public import HodgeConjecture.Realization.GeometricHodgeBridge

/-!
# Specialization coverage at the fixed Hodge target for the smooth quadric

Use a singleton family with the genuine cone contraction expressed in
ruling coordinates. The cycle map is the existing ordinary rational
divisor realization of the scheme product.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricHodgeTarget

open AlgebraicGeometry CategoryTheory ProjectiveLineProductBetti ProjectiveLineProductGraph
open ProjectiveLineProductChowFiberRealization QuadricSpecialization QuadricRulingHomology
open QuadricCoverage QuadricResidualTransport InvolutionSplitting

/-- Base change along the first factor followed by the smooth structure map. -/
instance product_smooth :
    SmoothOfRelativeDimension 2 (projectiveLineProductStructureMorphism ℂ) := by
  unfold projectiveLineProductStructureMorphism
  exact inferInstanceAs (SmoothOfRelativeDimension (1 + 1)
    (projectiveLineProductFst ℂ ≫ (projectiveLine ℂ ↘ Spec (.of ℂ))))

/-- An invariant functional is determined by its value on the ruling sum. -/
theorem invariant_detected (φ : Module.Dual ℚ ProductH2) (hf : φ.comp swap = φ)
    (hb : ∀ x ∈ Submodule.span ℚ {firstClass + secondClass}, φ x = 0) (z : ProductH2) :
    φ z = 0 := by
  have hz : φ (sign swap z) = 0 := by
    have he : φ (swap z) = φ z := LinearMap.congr_fun hf z
    rw [InvolutionSplitting.sign_apply, map_smul, map_sub, he, sub_self, smul_zero]
  have he := hb _ (remainder z)
  rwa [map_sub, hz, sub_zero] at he

theorem specialize_swap (z : ProductH2) : specialize (swap z) = specialize z := by
  change sp (rulings (swap z)) = sp (rulings z)
  rw [← T_rulings, sp_T]

/-- The project target in codimension one follows from the invariant
test on the known line and the chart lift on the vanishing line. -/
theorem target :
    GeometricHodge.At (projectiveLineProductStructureMorphism ℂ) 2 1 ordinaryChowCycleClass := by
  refine GeometricHodge.at_of_invariant_tests
    (f := projectiveLineProductStructureMorphism ℂ) (d := 2) (p := 1)
    (B := Submodule.span ℚ {firstClass + secondClass})
    (F := fun _ : Unit ↦ ConeH2) ordinaryChowCycleClass
    (fun _ ↦ specialize) (fun _ ↦ swap) sum_algebraic (fun _ ↦ specialize_swap) ?_ ?_
  · intro φ hf hb z _
    exact invariant_detected φ (hf ()) hb z
  · intro _
    exact specialize_comparison.1.le.trans coverage

end HodgeConjecture.QuadricHodgeTarget
