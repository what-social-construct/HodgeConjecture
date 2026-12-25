module

public import HodgeConjecture.Realization.Betti.QuadricResidualTransport
public import HodgeConjecture.Realization.Betti.SpecializationCoverage
import Mathlib.Tactic.NormNum

/-!
# Coverage for the quadric from a single algebraic class

Use the sum of the two rulings as the known class. Its pairing detects
all classes descending from the cone. On cohomology, subtract the sign
projection and use the one-chart calculation on the remainder.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricCoverage

open CategoryTheory ProjectiveLineProductBetti ProjectiveLineProductGraph
open ProjectiveLineProductChow ProjectiveLineProductChowFiberRealization
open ProjectiveLineConjugation (pointMap)
open QuadricRulingHomology QuadricSpecialization QuadricResidualSupport
open SingularHomologyEvaluation InvolutionSplitting LinearMap

/-- The pairing with the sum of the algebraic rulings is nondegenerate
on the line of classes pulled back from the cone. -/
theorem sum_pairing :
    evaluation ProductSpace 2 (firstClass + secondClass) (horizontal + vertical) = 2 := by
  rw [map_add (evaluation ProductSpace 2 (firstClass + secondClass)),
    evaluation_horizontal, evaluation_vertical]
  norm_num [coordinateProbe]

theorem cone_detected (z : ProductH2)
    (hd : ∃ w, SingularCochains.cohomologyPullback QuadricCone.coneMap 2 w = z)
    (hz : evaluation ProductSpace 2 z (horizontal + vertical) = 0) : z = 0 := by
  obtain ⟨a, rfl⟩ := graph_kernel_span z ((cone_image z).mp hd)
  rw [map_smul, LinearMap.smul_apply, sum_pairing, smul_eq_mul] at hz
  rw [(mul_eq_zero.mp hz).resolve_right (by norm_num), zero_smul]

/-- Actual singular homology is covered by one known line and the kernel
of the contraction. The proof tests only classes pulled back from the cone. -/
theorem homology_cover :
    ⊤ ≤ Submodule.span ℚ {horizontal + vertical} ⊔ ker sp := by
  apply (SingularSpecialization.cover_iff_pullback (n := 2) QuadricCone.coneMap).mpr
  intro z hd hb x _
  have hz := cone_detected z hd (hb _ (Submodule.subset_span (Set.mem_singleton _)))
  rw [hz, map_zero, LinearMap.zero_apply]

theorem homology_split :
    IsCompl (Submodule.span ℚ {horizontal + vertical}) (ker sp) := by
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (eq_top_iff.mpr homology_cover)⟩
  intro x hx hk
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  have h := (sp_zero_iff _).mp hk (firstClass + secondClass) (by simp)
  rw [map_smul, sum_pairing, smul_eq_mul] at h
  rw [(mul_eq_zero.mp h).resolve_right (by norm_num), zero_smul]

/-- The known cohomology class comes from a single explicit divisor. -/
theorem sum_algebraic :
    Submodule.span ℚ {firstClass + secondClass} ≤ range ordinaryChowCycleClass := by
  apply (Submodule.span_singleton_le_iff_mem _ _).mpr
  exact ⟨firstZeroRationalChowClass ℂ + secondZeroRationalChowClass ℂ,
    by rw [map_add, ordinaryChowCycleClass_first, ordinaryChowCycleClass_second]⟩

/-- Before using the homology identification, the graph test puts the
remainder after projection on the known line. -/
theorem remainder (z : ProductH2) :
    z - sign swap z ∈ Submodule.span ℚ {firstClass + secondClass} := by
  obtain ⟨a, ha⟩ := graph_kernel_span (z - sign swap z)
    (by rw [map_sub, QuadricResidualProbe.conjugation_sign, sub_self])
  exact Submodule.mem_span_singleton.mpr ⟨a, ha.symm⟩

theorem betti_split :
    IsCompl (Submodule.span ℚ {firstClass + secondClass}) (range (sign swap)) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    intro x hx hx'
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨z, hz⟩ := hx'
    have h := QuadricResidualProbe.diagonal_sign z
    rw [hz, map_smul, map_add, test_first, test_second, degree_id, smul_eq_mul, one_add_one_eq_two]
      at h
    rw [(mul_eq_zero.mp h).resolve_right (by norm_num), zero_smul]
  · rw [codisjoint_iff, eq_top_iff]
    intro z _
    exact Submodule.mem_sup.mpr ⟨_, remainder z, _, ⟨z, rfl⟩, sub_add_cancel z _⟩

/-- Coverage in the coordinates of the degeneration. -/
theorem specialization_cover :
    ⊤ ≤ Submodule.span ℚ {firstClass + secondClass} ⊔ ker specialize := by
  rw [QuadricResidualTransport.specialize_comparison.1, betti_split.sup_eq_top]

/-- The known line is proper. The signed class cannot be omitted. -/
theorem signed_outside : QuadricReflection.delta ∉ Submodule.span ℚ {firstClass + secondClass} := by
  intro h
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
  have he := congrArg (test pointMap) ha
  simp [QuadricReflection.delta_pairing] at he

/-- Combine two independent inputs, coverage and the local projected lift. -/
theorem algebraic (z : ProductH2) : z ∈ range ordinaryChowCycleClass := by
  have h := sup_le sum_algebraic QuadricResidualTransport.coverage
  rw [betti_split.sup_eq_top] at h
  exact h (show z ∈ (⊤ : Submodule ℚ ProductH2) from trivial)

end HodgeConjecture.QuadricCoverage
