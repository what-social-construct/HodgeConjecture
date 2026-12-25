module

public import HodgeConjecture.Realization.Betti.ProjectiveLineProductSwap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Detecting the anti-invariant part on a single affine chart

Use the one-dimensional overlap H¹ in Mayer–Vietoris to rule out an
anti-invariant class supported off the first chart. On this chart the
signed difference of the two fibers already generates H². Consequently
it generates the anti-invariant part globally. The argument uses no
spanning result for the ambient degree-two cohomology.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace HodgeConjecture.QuadricResidualSupport

open CategoryTheory ProjectiveLineProductBetti ProjectiveLineProductGraph
open ProjectiveLineProductAffineChartH2 ProjectiveLineProductAffineOverlapH2
open ProjectiveLineProductSpanning (overlapGenerator overlapH1_generated)
open ProjectiveLineConjugation (pointMap)
open SingularMayerVietoris

private abbrev restrictCharts := restriction ProductSpace U V 2

/-- A class supported off the first chart belongs to the image of the
connecting map from the overlap. -/
private theorem boundary_of_chart_zero (z : ProductH2) (hz : (restrictCharts z).1 = 0) :
    ∃ a : ℚ, z = a • connecting ProductSpace U V (chartSet_isOpen false)
      (chartSet_isOpen true) chartSet_cover 1 overlapGenerator := by
  have hd : difference ProductSpace U V 2 (restrictCharts z) = 0 := by
    have he := restriction_comp_difference ProductSpace U V
      (chartSet_isOpen false) (chartSet_isOpen true) chartSet_cover 2
    exact congrArg (fun f : ProductH2 ⟶ _ ↦ f z) he
  have hv : (restrictCharts z).2 = 0 := by
    rw [difference_apply, hz, map_zero, zero_sub] at hd
    apply overlapRestriction_injective
    simpa only [map_zero] using neg_eq_zero.mp hd
  let S := unionSequence ProductSpace U V
    (chartSet_isOpen false) (chartSet_isOpen true) chartSet_cover 1
  have hS : S.Exact := unionSequence_exact ProductSpace U V
    (chartSet_isOpen false) (chartSet_isOpen true) chartSet_cover 1
  have hg : S.g = restrictCharts := by
    simpa only [S, restrictCharts, Nat.reduceAdd] using unionSequence_g ProductSpace U V
      (chartSet_isOpen false) (chartSet_isOpen true) chartSet_cover 1
  obtain ⟨t,ht⟩ := (ShortComplex.moduleCat_exact_iff S).mp hS z
    (by rw [hg]; exact Prod.ext hz hv)
  have hf : S.f = connecting ProductSpace U V
      (chartSet_isOpen false) (chartSet_isOpen true) chartSet_cover 1 := by
    simpa only [S] using unionSequence_f ProductSpace U V
      (chartSet_isOpen false) (chartSet_isOpen true) chartSet_cover 1
  rw [hf] at ht
  have he : connecting ProductSpace U V (chartSet_isOpen false)
      (chartSet_isOpen true) chartSet_cover 1 t = z := ht
  obtain ⟨a,ha⟩ := overlapH1_generated t
  rw [ha, map_smul] at he
  exact ⟨a,he.symm⟩

/-- The overlap leaves at most the first ruling invisible on this chart. -/
private theorem chart_zero_span (z : ProductH2)
    (hz : SingularCochains.cohomologyPullback
      (SingularSubcomplexes.subsetInclusion ProductSpace U) 2 z = 0) :
    ∃ a : ℚ, z = a • firstClass := by
  obtain ⟨a,ha⟩ := boundary_of_chart_zero firstClass
    (by rw [restrictCharts, restriction_apply]; exact chart_firstClass_eq_zero false)
  obtain ⟨b,hb⟩ := boundary_of_chart_zero z
    (by rw [restrictCharts, restriction_apply]; exact hz)
  have hn : a ≠ 0 := by
    intro hzero
    rw [hzero, zero_smul] at ha
    exact firstClass_ne_zero ha
  refine ⟨b / a, ?_⟩
  rw [ha, smul_smul, div_mul_cancel₀ _ hn]
  exact hb

/-- Classes whose restriction to the shrinking sphere vanishes lie on
the ruling-sum line. Compute the chart coefficient before using the graph. -/
theorem graph_kernel_span (z : ProductH2) (hz : test pointMap z = 0) :
    ∃ a : ℚ, z = a • (firstClass + secondClass) := by
  obtain ⟨a, ha⟩ := chartH2_generated false (SingularCochains.cohomologyPullback
    (SingularSubcomplexes.subsetInclusion ProductSpace U) 2 z)
  obtain ⟨b, hb⟩ := chart_zero_span (z - a • (firstClass + secondClass)) (by
    rw [map_sub, map_smul, map_add, chart_firstClass_eq_zero false, zero_add, ha, sub_self])
  have h := congrArg (test pointMap) hb
  have hzero : b = 0 := by simpa [hz] using h.symm
  rw [hzero, zero_smul] at hb
  exact ⟨a, sub_eq_zero.mp hb⟩

/-- The anti-invariant part has no nonzero element vanishing on this chart. -/
theorem anti_chart_zero (z : ProductH2) (h : swap z = -z)
    (hz : SingularCochains.cohomologyPullback
      (SingularSubcomplexes.subsetInclusion ProductSpace U) 2 z = 0) : z = 0 := by
  obtain ⟨a, e⟩ := chart_zero_span z hz
  rw [e, map_smul, swap_first] at h
  have he := congrArg (test (𝟙 Line)) h
  simp only [map_neg, map_smul, test_second, degree_id, test_first, smul_eq_mul, mul_one] at he
  have hb0 : a = 0 := by linarith
  rw [e, hb0, zero_smul]

/-- Restriction to the chart detects every anti-invariant class. There
the signed difference already generates the entire degree-two group. -/
theorem anti_supported (z : ProductH2) (h : swap z = -z) :
    ∃ a : ℚ, z = a • (secondClass - firstClass) := by
  obtain ⟨a,ha⟩ := chartH2_generated false (SingularCochains.cohomologyPullback
    (SingularSubcomplexes.subsetInclusion ProductSpace U) 2 z)
  refine ⟨a, sub_eq_zero.mp (anti_chart_zero _ ?_ ?_)⟩
  · rw [map_sub, h, map_smul, map_sub, swap_second, swap_first,
      ← neg_sub secondClass, smul_neg, neg_sub_neg, neg_sub]
  · rw [map_sub, map_smul, map_sub, chart_firstClass_eq_zero false, sub_zero, ha, sub_self]

/-- The graph of conjugation normalizes the signed coefficient. -/
theorem anti_formula (z : ProductH2) (h : swap z = -z) :
    z = (-test pointMap z / 2) • (secondClass - firstClass) := by
  obtain ⟨a,rfl⟩ := anti_supported z h
  rw [map_smul, map_sub, test_first, test_second, degree_conj, smul_eq_mul]
  congr 1
  ring

end HodgeConjecture.QuadricResidualSupport

end
