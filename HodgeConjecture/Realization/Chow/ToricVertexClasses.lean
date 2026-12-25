module

public import HodgeConjecture.Geometry.DiagonalVertexCurveFinite
public import HodgeConjecture.Realization.Chow.ProjectiveLinePointTransport
public import HodgeConjecture.Realization.ToricClosedSupport
public import HodgeConjecture.Realization.Chow.Examples.SheetSymmetryTest

/-!
# Ordered vertices as zero-cycles

Every ordered vertex is rationally equivalent to the common value of
the compactified curves at one. The resulting zero-cycle realization of
the split residual factors through total degree. The comparison with an
independent target is a separate hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace HodgeConjecture.ToricVertexClasses

open AlgebraicGeometry CategoryTheory SchemeCycles DiagonalToric DiagonalVertexCurve
open ToricSupportedComparison ProjectiveLinePointTransport
open SplitChowCorrespondence SplitResidualProbes SplitDiagonalAction
open SheetSymmetryTest (total total_edge)

attribute [local instance] toric_noetherian

variable {I : Type} [DecidableEq I] [Fintype I] {i j : I} (hij : i ≠ j)

local instance toricProper : IsProper (toricBase I) := ProjectiveToric.proper _ _

abbrev grading (I : Type) [DecidableEq I] [Fintype I] :=
  DimensionFunction.ofLocallyOfFiniteType ℂ (variety ℂ I) (toricBase I)

abbrev point := vertex ℂ hij (default : Spec (.of ℂ))

theorem point_degree : grading I (point hij) = 0 := by
  have := curve_finite hij
  rw [point, ← zero hij]
  exact image_dimension_zero (toricBase I) (curve hij) (curve_over hij) _
    (ProjectiveLineSquareChow.zero_ne_genericPoint ℂ)

def vertexClass := reducedPointClass (grading I) (point hij) (point_degree hij)

private theorem vertex_class_eq {y : variety ℂ I} (hy : grading I y = 0)
    (he : curve hij (unitParameter default) = y) :
    vertexClass hij = reducedPointClass (grading I) y hy := by
  have := curve_finite hij
  have h := image_point_class_eq (toricBase I) (curve hij) (curve_over hij) _ _
    (ProjectiveLineSquareChow.zero_ne_genericPoint ℂ) unit_ne_generic
  -- Rewrite the underlying points before supplying degree witnesses.
  have aux (a b : variety ℂ I) (ha : grading I a = 0) (hb : grading I b = 0)
      (hab : a = b) : reducedPointClass (grading I) a ha =
        reducedPointClass (grading I) b hb := by subst b; rfl
  exact (aux _ _ _ _ (zero hij).symm).trans (h.trans (aux _ _ _ _ he))

/-- Any two rays give the same class, even for disjoint pairs of labels. -/
theorem vertexClass_eq {a b : I} (hab : a ≠ b) : vertexClass hij = vertexClass hab := by
  have := curve_finite hij
  have h := image_dimension_zero (toricBase I) (curve hij) (curve_over hij) _ unit_ne_generic
  refine (vertex_class_eq hij h rfl).trans (vertex_class_eq hab h ?_).symm
  exact congrArg (fun f : Spec (.of ℂ) ⟶ variety ℂ I ↦ f default) (unit_eq hab hij)

/-- In particular the two ends of the same curve agree in rational Chow. -/
theorem vertexClass_transpose : vertexClass hij.symm = vertexClass hij :=
  vertexClass_eq hij.symm hij

variable (K : Type) [Field K]

/-- Extend the vertex assignment by zero on the diagonal. -/
def realize : EndAlgebra K I →ₗ[ℚ] RationalChowGroup (grading I) 0 :=
  ∑ j : I, ∑ i : I, ((Matrix.entryLinearMap ℚ ℚ j i).comp
    (matrixAlgEquiv K I).toLinearEquiv.toLinearMap).smulRight
      (if h : i ≠ j then vertexClass h else 0)

theorem realize_edge (a b : I) :
    realize K (edge K a b) = if h : a ≠ b then vertexClass h else 0 := by
  simp only [realize, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, AlgEquiv.toLinearEquiv_apply,
    Matrix.entryLinearMap_apply, edge_entries]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · rw [ite_eq_left (show a = a ∧ b = b from ⟨rfl, rfl⟩), one_smul]
    · intro i _ hi
      rw [ite_eq_right (show ¬(a = i ∧ b = b) from fun h ↦ hi h.1.symm), zero_smul]
    · simp
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro i _
    rw [ite_eq_right (show ¬(a = i ∧ b = j) from fun h ↦ hj h.2.symm), zero_smul]
  · simp

theorem realize_residual (x : EndAlgebra K I) (hx : x ∈ residual K I) :
    realize K x = total K I x • vertexClass hij := by
  let F := realize K - (total K I).smulRight (vertexClass hij)
  have h : ∀ a b : I, a ≠ b → F (edge K a b) = 0 := by
    intro a b hab
    unfold F
    rw [LinearMap.sub_apply, LinearMap.smulRight_apply,
      total_edge, one_smul, realize_edge, dite_eq_left hab, vertexClass_eq hab hij, sub_self]
  exact sub_eq_zero.mp ((vanishes_on_residual_iff_edges K F).mpr h x hx)

include hij in
theorem realize_cubic : realize K (cubic K i j) = 0 := by
  rw [cubic_eq K hij, map_sub, realize_edge, realize_edge, dite_eq_left hij.symm, dite_eq_left hij,
    vertexClass_transpose hij, sub_self]

theorem realize_quadratic : realize K (quadratic K i j) = (-2 : ℚ) • vertexClass hij := by
  rw [quadratic_eq K hij, map_neg, map_add, realize_edge, realize_edge, dite_eq_left hij,
    dite_eq_left hij.symm, vertexClass_transpose hij, neg_smul, two_smul]

end HodgeConjecture.ToricVertexClasses
