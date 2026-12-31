module

public import HodgeConjecture.Realization.Betti.PinchKernel
public import HodgeConjecture.Realization.QuadricHodgeTarget

/-!
# A single ruling and the collapsing graph on the quadric

The chart calculation tests invariant functionals on just one ruling.
Independently, the collapse theorem reduces the lifting problem to the
generator of the source of the graph. Its image is the difference of the
rulings. For the cycle map, only the chosen ruling and compatibility with
exchange on that ruling are used.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricGeometricTests

open AlgebraicGeometry CategoryTheory SingularCochains SingularHomologyEvaluation
open ProjectiveLineBettiCohomology ProjectiveLineProductBetti ProjectiveLineProductGraph
open ProjectiveLineProductChow ProjectiveLineProductChowFiberRealization
open ProjectiveLineConjugation (pointMap)
open QuadricSpecialization QuadricRulingHomology QuadricMonodromy
open QuadricGraphNeighborhood (closed_A open_U A_subset_U graphHomotopy)
open QuadricCone (coneMap coneHomeomorph coneHomeomorph_pinch)

/-- The cone contraction kills exactly the homology carried by the graph.
The proof uses its neighborhood homotopy and the homeomorphism with the
quotient, without a dimension calculation on the smooth or singular fiber. -/
theorem cone_kernel :
    LinearMap.ker sp = LinearMap.range (push (graph pointMap) 2) :=
  PinchDescent.push_kernel (graph pointMap) coneMap closed_A open_U A_subset_U
    QuadricGraphNeighborhood.first graphHomotopy coneHomeomorph coneHomeomorph_pinch
    (by decide : 2 ≠ 0)

theorem line_generator : Submodule.span ℚ {lineCycle} = ⊤ := by
  apply eq_top_iff.mpr
  intro y _
  refine Submodule.mem_span_singleton.mpr ⟨evaluation Line 2 coverGenerator y, ?_⟩
  apply SingularHomologyEvaluation.ext
  intro z
  have hz : h2Equiv z • coverGenerator = z :=
    h2Equiv.injective (by rw [map_smul, h2Equiv_coverGenerator, smul_eq_mul, mul_one])
  rw [map_smul, evaluation_lineCycle, smul_eq_mul, mul_comm]
  simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul] using
    congrArg (fun t ↦ evaluation Line 2 t y) hz

/-- The fixed functional test uses the graph chart and the actual return
map on the first ruling. It makes no assumption about a cycle map. -/
theorem detect (φ : Module.Dual ℚ ProductH2) (hf : φ.comp monodromy = φ)
    (h : φ firstClass = 0) (z : ProductH2) : φ z = 0 := by
  have hs : φ secondClass = 0 := by
    rw [← monodromy_first]
    exact (LinearMap.congr_fun hf firstClass).trans h
  obtain ⟨a, ha⟩ := QuadricResidualSupport.graph_kernel_span
    (z - test pointMap z • firstClass) (by simp)
  rw [sub_eq_iff_eq_add.mp ha, map_add, map_smul, map_add, h, hs,
    map_smul, h, add_zero, smul_zero, smul_zero, add_zero]

variable (cl : Chow →ₗ[ℚ] ProductH2)

/-- One algebraic representative of the pushed generator suffices for all
classes in the kernel. -/
theorem lift_of_graph (g : Chow) (hg : rulings (cl g) = vanishingCycle) :
    LinearMap.ker specialize ≤ LinearMap.range cl := by
  refine PinchDescent.kernel_lift_of_generators (graph pointMap) coneMap
    closed_A open_U A_subset_U QuadricGraphNeighborhood.first graphHomotopy
    coneHomeomorph coneHomeomorph_pinch (by decide : 2 ≠ 0)
    rulings.toLinearMap rulings.injective cl {lineCycle} line_generator ?_
  rintro _ (rfl : _ = lineCycle)
  exact ⟨g, hg⟩

/-- Recover a Chow representative on the kernel by evaluation on the
first ruling. The coefficient of the pushed sphere is one there. -/
def kernelSection (g : Chow) : LinearMap.ker specialize →ₗ[ℚ] Chow :=
  ((evaluation ProductSpace 2 firstClass).comp
    (rulings.toLinearMap.comp (LinearMap.ker specialize).subtype)).smulRight g

theorem kernelSection_spec (g : Chow) (hg : rulings (cl g) = vanishingCycle)
    (z : LinearMap.ker specialize) : cl (kernelSection g z) = z.val := by
  have hz : rulings z.val ∈ LinearMap.ker sp := z.property
  rw [cone_kernel] at hz
  obtain ⟨y, hy⟩ := hz
  have h : y ∈ Submodule.span ℚ {lineCycle} := by rw [line_generator]; trivial
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp h
  rw [map_smul] at hy
  change a • vanishingCycle = rulings z.val at hy
  apply rulings.injective
  change rulings (cl (evaluation ProductSpace 2 firstClass (rulings z.val) • g)) = _
  rw [map_smul, map_smul, hg, ← hy, map_smul, evaluation_vanishingCycle,
    test_first, smul_eq_mul, mul_one]

/-- The signed ruling difference supplies an explicit section for the
ordinary cycle map over the actual specialization kernel. -/
theorem signed_section (z : LinearMap.ker specialize) :
    ordinaryChowCycleClass (kernelSection signedRulings z) = z.val :=
  kernelSection_spec ordinaryChowCycleClass signedRulings rulings_delta z

/-- The known ruling misses a nonzero class carried by the collapsed graph. -/
theorem kernel_outside_known :
    QuadricReflection.delta ∈ LinearMap.ker specialize ∧
    QuadricReflection.delta ∉ Submodule.span ℚ {firstClass} := by
  constructor
  · change rulings QuadricReflection.delta ∈ LinearMap.ker sp
    rw [rulings_delta, cone_kernel]
    exact ⟨lineCycle, rfl⟩
  · intro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
    have hzero := congrArg (test (𝟙 Line)) ha
    simp [QuadricReflection.delta_eq] at hzero
    exact QuadricReflection.delta_ne_zero (ha.symm.trans (by rw [hzero, zero_smul]))

/-- Exchange compatibility is required only on the selected ruling. -/
theorem graph_witness (c : Chow) (hc : cl c = firstClass)
    (he : cl (QuadricRulingPush.push c) = monodromy (cl c)) :
    rulings (cl (QuadricRulingPush.push c - c)) = vanishingCycle := by
  rw [map_sub, he, hc, monodromy_first, map_sub, rulings_second, rulings_first,
    vanishingCycle_eq]

theorem target_of_ruling (c : Chow) (hc : cl c = firstClass)
    (he : cl (QuadricRulingPush.push c) = monodromy (cl c)) :
    GeometricHodge.At (projectiveLineProductStructureMorphism ℂ) 2 1 cl := by
  refine GeometricHodge.at_of_invariant_tests
    (f := projectiveLineProductStructureMorphism ℂ) (d := 2) (p := 1)
    (B := Submodule.span ℚ {firstClass}) (F := fun _ : Unit ↦ ConeH2)
    cl (fun _ ↦ specialize) (fun _ ↦ monodromy) ?_ ?_ ?_ ?_
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨c, hc⟩
  · intro _ z
    rw [monodromy_eq_swap, QuadricHodgeTarget.specialize_swap]
  · intro φ hf hb z _
    exact detect φ (hf ()) (hb _ (Submodule.subset_span (Set.mem_singleton _))) z
  · exact fun _ ↦ lift_of_graph cl _ (graph_witness cl c hc he)

/-- The actual ordinary divisor map satisfies the two computations. -/
theorem target :
    GeometricHodge.At (projectiveLineProductStructureMorphism ℂ) 2 1 ordinaryChowCycleClass := by
  refine target_of_ruling ordinaryChowCycleClass (firstZeroRationalChowClass ℂ)
    ordinaryChowCycleClass_first ?_
  rw [QuadricRulingPush.push_first, ordinaryChowCycleClass_second,
    ordinaryChowCycleClass_first, monodromy_first]

end HodgeConjecture.QuadricGeometricTests
