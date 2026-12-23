module

public import HodgeConjecture.Realization.Betti.SingularHomologyEvaluation
public import HodgeConjecture.Realization.Betti.QuadricReflection
public import HodgeConjecture.Realization.Betti.QuadricMonodromy

/-!
# The two ruling cycles and the vanishing sphere in rational singular homology

Push the normalized generator of the line along the graph and along the
two algebraic coordinate sections. Evaluation identifies the conjugation
graph with the horizontal ruling minus the vertical ruling. The resulting
identification of degree-two cohomology with homology intertwines exchange
of the ruling classes with the monodromy pushforward.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.QuadricRulingHomology

open AlgebraicGeometry CategoryTheory ProjectiveLineProductBetti ProjectiveLineProductGraph
open ProjectiveLineBettiCohomology ProjectiveLineProductSpanning
open ProjectiveLineConjugation (pointMap)
open QuadricReflection QuadricMonodromy SingularCochains SingularHomologyEvaluation

/-- The class evaluating to one on the affine-cover generator. -/
def lineCycle : Homology Line 2 :=
  have : FiniteDimensional ℚ (Cohomology Line 2) := Module.Finite.equiv h2Equiv.symm
  represent Line 2 h2Equiv.toLinearMap

theorem evaluation_lineCycle (z : Cohomology Line 2) :
    evaluation Line 2 z lineCycle = h2Equiv z := by
  have : FiniteDimensional ℚ (Cohomology Line 2) := Module.Finite.equiv h2Equiv.symm
  exact evaluation_represent Line 2 h2Equiv.toLinearMap z

/-- Push the generator along the graph in the actual scheme product. -/
def graphCycle (f : Line ⟶ Line) : Homology ProductSpace 2 :=
  push (graph f) 2 lineCycle

theorem evaluation_graphCycle (f : Line ⟶ Line) (z : ProductH2) :
    evaluation ProductSpace 2 z (graphCycle f) = test f z := by
  rw [graphCycle, ← natural, evaluation_lineCycle]
  rfl

/-- The sphere parametrized by the graph of complex conjugation. -/
def vanishingCycle : Homology ProductSpace 2 := graphCycle pointMap

theorem evaluation_vanishingCycle (z : ProductH2) :
    evaluation ProductSpace 2 z vanishingCycle = test pointMap z :=
  evaluation_graphCycle pointMap z

theorem evaluation_delta_vanishingCycle :
    evaluation ProductSpace 2 delta vanishingCycle = -2 :=
  (evaluation_vanishingCycle delta).trans delta_pairing

theorem vanishingCycle_ne_zero : vanishingCycle ≠ 0 := by
  intro h
  have e := evaluation_vanishingCycle firstClass
  rw [h, map_zero, test_first] at e
  exact zero_ne_one e

/-- The same normalization on canonical complex points, used for the scheme sections. -/
def canonicalLineCycle : Homology (SchemeBetti.space lineStructure) 2 :=
  have : FiniteDimensional ℚ LineH2 := Module.Finite.equiv lineCoordinate.symm
  represent (SchemeBetti.space lineStructure) 2 lineCoordinate.toLinearMap

theorem evaluation_canonicalLineCycle (z : LineH2) :
    evaluation (SchemeBetti.space lineStructure) 2 z canonicalLineCycle = lineCoordinate z := by
  have : FiniteDimensional ℚ LineH2 := Module.Finite.equiv lineCoordinate.symm
  exact evaluation_represent (SchemeBetti.space lineStructure) 2 lineCoordinate.toLinearMap z

/-- The vertical line `{0} × P¹`, with the first coordinate fixed. -/
def vertical : Homology ProductSpace 2 :=
  push (SchemeBetti.map (projectiveLineProductZeroFirst ℂ) zeroFirst_over) 2 canonicalLineCycle

/-- The horizontal line `P¹ × {0}`, with the second coordinate fixed. -/
def horizontal : Homology ProductSpace 2 :=
  push (SchemeBetti.map (projectiveLineProductZeroSecond ℂ) zeroSecond_over) 2 canonicalLineCycle

theorem evaluation_vertical (z : ProductH2) :
    evaluation ProductSpace 2 z vertical = (coordinateProbe z).2 := by
  rw [vertical, ← natural, evaluation_canonicalLineCycle]
  rfl

theorem evaluation_horizontal (z : ProductH2) :
    evaluation ProductSpace 2 z horizontal = (coordinateProbe z).1 := by
  rw [horizontal, ← natural, evaluation_canonicalLineCycle]
  rfl

theorem homology_ext {x y : Homology ProductSpace 2}
    (h₁ : evaluation ProductSpace 2 firstClass x = evaluation ProductSpace 2 firstClass y)
    (h₂ : evaluation ProductSpace 2 secondClass x = evaluation ProductSpace 2 secondClass y) :
    x = y := by
  apply SingularHomologyEvaluation.ext
  intro z
  obtain ⟨a, b, rfl⟩ := classes_span z
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h₁, h₂]

/-- Pair each divisor class with the fundamental cycle of its ruling.
The two evaluations in the inverse occur in opposite order because each
projection class restricts to zero on its own fiber. -/
def rulings : ProductH2 ≃ₗ[ℚ] Homology ProductSpace 2 where
  toFun z := (coordinateProbe z).1 • vertical + (coordinateProbe z).2 • horizontal
  invFun c := coordinateSection
    (evaluation ProductSpace 2 secondClass c, evaluation ProductSpace 2 firstClass c)
  map_add' x y := by simp only [map_add, Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' a z := by simp [smul_add, smul_smul]
  left_inv z := by
    apply coordinateProbe_injective
    rw [coordinateProbe_section]
    simp [evaluation_vertical, evaluation_horizontal, coordinateProbe]
  right_inv c := by
    simp only [coordinateProbe_section]
    apply homology_ext <;> simp [evaluation_vertical, evaluation_horizontal, coordinateProbe]

theorem rulings_apply (z : ProductH2) :
    rulings z = (coordinateProbe z).1 • vertical + (coordinateProbe z).2 • horizontal := rfl

theorem rulings_symm_apply (c : Homology ProductSpace 2) :
    rulings.symm c = coordinateSection
      (evaluation ProductSpace 2 secondClass c, evaluation ProductSpace 2 firstClass c) := rfl

@[simp] theorem rulings_first : rulings firstClass = vertical := by
  simp [rulings_apply, coordinateProbe]

@[simp] theorem rulings_second : rulings secondClass = horizontal := by
  simp [rulings_apply, coordinateProbe]

theorem evaluation_rulings (z w : ProductH2) :
    evaluation ProductSpace 2 z (rulings w) =
      (coordinateProbe w).1 * (coordinateProbe z).2 +
        (coordinateProbe w).2 * (coordinateProbe z).1 := by
  rw [rulings_apply, map_add, map_smul, map_smul, evaluation_vertical, evaluation_horizontal]
  rfl

theorem vanishingCycle_eq : vanishingCycle = horizontal - vertical := by
  apply SingularHomologyEvaluation.ext
  intro z
  rw [evaluation_vanishingCycle, test_conj, map_sub, evaluation_horizontal, evaluation_vertical]

theorem rulings_delta : rulings delta = vanishingCycle := by
  rw [delta_eq, map_sub, rulings_second, rulings_first, vanishingCycle_eq]

theorem rulings_symm_vanishingCycle : rulings.symm vanishingCycle = delta :=
  rulings.symm_apply_eq.mpr rulings_delta.symm

/-- The actual pushforward by the parameter change acts by exchange of the rulings. -/
theorem rulings_swap (z : ProductH2) :
    rulings (swap z) = push monodromyMap 2 (rulings z) := by
  have h₁ : cohomologyPullback monodromyMap 2 firstClass = secondClass := monodromy_first
  have h₂ : cohomologyPullback monodromyMap 2 secondClass = firstClass := monodromy_second
  obtain ⟨a, b, rfl⟩ := classes_span z
  apply homology_ext <;>
    rw [← natural] <;>
    simp [h₁, h₂, evaluation_vertical, evaluation_horizontal, coordinateProbe]

end HodgeConjecture.QuadricRulingHomology

end
