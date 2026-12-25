module

public import HodgeConjecture.Realization.Betti.CommonFixed
public import HodgeConjecture.Realization.CommonFixedTarget
public import HodgeConjecture.Realization.QuadricHodgeTarget
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Fixed functionals and one normalization on the quadric

On cohomology the fixed functionals are the diagonal graph readings up
to scalar. On homology the fixed functionals are exactly the pullbacks
from the cone. For a proposed cycle map it suffices to normalize one
ruling and check compatibility with geometric exchange.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricCommonFixed

open AlgebraicGeometry CategoryTheory CommonFixed InvolutionSplitting
open ProjectiveLineProductBetti ProjectiveLineProductGraph ProjectiveLineProductChow
open ProjectiveLineProductChowFiberRealization
open ProjectiveLineConjugation (pointMap)
open QuadricHodgeTarget QuadricRulingPush QuadricSpecialization
open QuadricReflection (delta delta_eq delta_ne_zero)
open QuadricMonodromy

/-- The rank-one formula obtained from the chart lift. -/
theorem reflection (z : ProductH2) : swap z = z + test pointMap z • delta := by
  calc
    swap z = z - (2 : ℚ) • sign swap z := by
      rw [InvolutionSplitting.sign_apply]
      module
    _ = _ := by
      rw [QuadricResidualProbe.sign_from_chart, delta_eq]
      module

/-- The actual parameter change agrees with exchange. The graph kernel
calculation suffices to compare them on a general input. -/
theorem monodromy_from_chart : monodromy = swap := by
  apply LinearMap.ext
  intro z
  obtain ⟨a, ha⟩ := QuadricResidualSupport.graph_kernel_span
    (z - test pointMap z • firstClass) (by simp)
  rw [sub_eq_iff_eq_add.mp ha]
  simp only [map_add, map_smul, monodromy_first, monodromy_second, swap_first, swap_second]

/-- Every functional fixed under pullback around the parameter loop is
a scalar multiple of restriction to the diagonal. -/
theorem betti_fixed :
    fixedDual (fun _ : Unit ↦ monodromy) = Submodule.span ℚ {test (𝟙 Line)} := by
  rw [monodromy_from_chart]
  ext φ
  rw [mem_fixedDual, Submodule.mem_span_singleton]
  constructor
  · intro h
    let a := φ (firstClass + secondClass) / 2
    let ψ := φ - a • test (𝟙 Line)
    have hf : ψ.comp swap = ψ := by
      apply LinearMap.ext
      intro z
      have he : φ (swap z) = φ z := LinearMap.congr_fun (h ()) z
      simp only [ψ, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        he, QuadricResidualProbe.diagonal_swap]
    have hb : ∀ x ∈ Submodule.span ℚ {firstClass + secondClass}, ψ x = 0 := by
      intro x hx
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul]
      suffices ψ (firstClass + secondClass) = 0 by rw [this, smul_zero]
      simp only [ψ, a, LinearMap.sub_apply, LinearMap.smul_apply, map_add, test_first,
        test_second, degree_id, smul_eq_mul]
      ring
    refine ⟨a, (sub_eq_zero.mp (show ψ = 0 from ?_)).symm⟩
    exact LinearMap.ext fun z ↦ invariant_detected ψ hf hb z
  · rintro ⟨a, rfl⟩ _
    exact LinearMap.ext fun z ↦ congrArg (fun r : ℚ ↦ a • r)
      (QuadricResidualProbe.diagonal_swap z)

/-- For the contraction, all invariant functionals on homology factor
through the special fiber. Use singular evaluation and the chart, without
the ruling identification between homology and cohomology. -/
theorem homology_fixed :
    fixedDual (fun _ : Unit ↦ T) = LinearMap.range sp.dualMap := by
  have h := SingularSpecialization.common_fixed_iff
    (Y := fun _ : Unit ↦ TopCat.of (QuadricCone.Fiber 0)) 2
    (fun _ ↦ monodromyMap) (fun _ ↦ QuadricCone.coneMap)
  suffices fixedDual (fun _ : Unit ↦ T) = (⨅ _ : Unit, LinearMap.range sp.dualMap) by
    simpa using this
  apply h.mpr
  intro z
  change (∀ _ : Unit, monodromy z = z) ↔
    ∀ _ : Unit, ∃ w, SingularCochains.cohomologyPullback QuadricCone.coneMap 2 w = z
  simp only [forall_const, cone_image, monodromy_from_chart, reflection, add_eq_left,
    smul_eq_zero, or_iff_left delta_ne_zero]

/-- One normalized ruling detects the fixed line and has a nonzero
reading against the moving direction. -/
theorem target_of_one (cl : Chow →ₗ[ℚ] ProductH2)
    (hfirst : cl (firstZeroRationalChowClass ℂ) = firstClass)
    (square : ∀ a, cl (push a) = monodromy (cl a)) :
    GeometricHodge.At (projectiveLineProductStructureMorphism ℂ) 2 1 cl := by
  have hmove : test pointMap (cl (firstZeroRationalChowClass ℂ)) ≠ 0 := by
    rw [hfirst, test_first]
    exact one_ne_zero
  have hfixed (a : ℚ) : (a • test (𝟙 Line)) firstClass = a := by
    rw [LinearMap.smul_apply, test_first, smul_eq_mul, mul_one]
  refine GeometricHodge.at_of_reachable_variations
    (f := projectiveLineProductStructureMorphism ℂ) (d := 2) (p := 1)
    (B := Submodule.span ℚ {firstClass}) cl
    (fun _ : Unit ↦ monodromy) (fun _ ↦ delta) (fun _ ↦ test pointMap)
    (fun _ z ↦ (LinearMap.congr_fun monodromy_from_chart z).trans (reflection z))
    (fun _ ↦ push) (fun _ ↦ square) ?_ ?_ ?_
  · intro j
    exact ⟨j, firstZeroRationalChowClass ℂ, hmove, .refl⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨_, hfirst⟩
  · intro φ hf hb z _
    rw [betti_fixed, Submodule.mem_span_singleton] at hf
    obtain ⟨a, rfl⟩ := hf
    have ha : a = 0 := (hfixed a).symm.trans
      (hb firstClass (Submodule.subset_span (Set.mem_singleton _)))
    rw [ha, zero_smul, LinearMap.zero_apply]

theorem target :
    GeometricHodge.At (projectiveLineProductStructureMorphism ℂ) 2 1 ordinaryChowCycleClass :=
  target_of_one ordinaryChowCycleClass ordinaryChowCycleClass_first
    (fun a ↦ (realize_push a).trans (LinearMap.congr_fun monodromy_from_chart.symm _))

end HodgeConjecture.QuadricCommonFixed
