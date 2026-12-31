module

public import HodgeConjecture.Realization.GeometricCycleFamily
public import HodgeConjecture.Realization.GeometricFilteredComparison
public import HodgeConjecture.Realization.DeRham.ProjectiveComparison

/-!
# Local criteria for the geometric Hodge statement

In codimension zero the exact obstruction is a pair of complex points
in the same algebraic component but different path components. The
positive-codimension inputs are local traces, residues and period ranks.
Projectivity supplies the topology hypotheses of the comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GeometricHodge

open AlgebraicGeometry CategoryTheory TopologicalSpace

section Components

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType f]
  [IsNoetherian X] (d : ℕ) [SmoothOfRelativeDimension d f]

/-- Different path components are distinguished by a rational zero-class. -/
private def pathIndicator (x : Scheme.ComplexPoints f) :
    SingularDegreeZero.H0 (Scheme.ComplexPoints f) := by
  classical
  let g (y : Scheme.ComplexPoints f) : ℚ := if Joined x y then 1 else 0
  refine ⟨fun σ ↦ g (σ default), (SingularDegreeZero.mem_kernel_iff _ _).mpr ?_⟩
  intro γ
  have he (y z : Scheme.ComplexPoints f) (h : Joined y z) : g y = g z := by
    have hj : Joined x y ↔ Joined x z := ⟨fun a ↦ a.trans h, fun b ↦ b.trans h.symm⟩
    simp [g, hj]
  exact he _ _ ((PathConnectedSpace.joined _ _).map γ.continuous)

theorem same_reading {a : genericPoints X} {x y : Scheme.ComplexPoints f}
    (hx : x ∈ componentPoints f a) (hy : y ∈ componentPoints f a) (z : Chow f d 0) :
    readZero f x (componentCycleZero f d z) = readZero f y (componentCycleZero f d z) := by
  classical
  rw [← reconstructZero_leftInverse f d z]
  simp only [reconstructZero, LinearMap.sum_apply, LinearMap.smulRight_apply, map_sum, map_smul,
    readZero_generator f d _ hx, readZero_generator f d _ hy]

/-- The connection hypothesis for the component map is also necessary. -/
theorem at_zero_iff_componentPaths :
    At f d 0 (componentCycleZero f d) ↔ ComponentPaths f := by
  classical
  refine ⟨?_, at_zero_of_componentPaths f d⟩
  intro h a x hx y hy
  let e := (SingularCochains.cohomologyZeroIso (Scheme.ComplexPoints f)).toLinearEquiv
  obtain ⟨z, hz⟩ := h (e.symm (pathIndicator f x)) (by rw [hodgeClasses_zero]; trivial)
  have hr := same_reading f d hx hy z
  rw [hz] at hr
  change SingularDegreeZero.eval _ (e (e.symm _)) x =
    SingularDegreeZero.eval _ (e (e.symm _)) y at hr
  rw [LinearEquiv.apply_symm_apply] at hr
  by_contra hn
  change (if Joined x x then (1 : ℚ) else 0) = (if Joined x y then 1 else 0) at hr
  simp [Joined.refl, hn] at hr

include d in
/-- Finitely many component evaluations are sufficient for finiteness of H⁰. -/
theorem finite_betti_zero (hc : ComponentPaths f) : FiniteDimensional ℚ (Betti f 0) := by
  classical
  let : Fintype (genericPoints X) :=
    (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).fintype
  let r := LinearMap.pi (fun a : genericPoints X ↦ readZero f (component_nonempty f a).choose)
  apply FiniteDimensional.of_injective r
  intro x y hxy
  apply (reconstructZero_rightInverse f d hc).injective
  simp only [reconstructZero, LinearMap.sum_apply, LinearMap.smulRight_apply]
  exact Finset.sum_congr rfl (fun a _ ↦ congrArg (fun q : ℚ ↦ q • componentGenerator f d a)
    (congrFun hxy a))

end Components

theorem comparison_zero_of_componentPaths (V : Variety) (hc : ComponentPaths V.map) :
    Function.Bijective
      (Scheme.ComplexPoints.holomorphicBettiComparison (x := V.map) V.dim 0) := by
  let : FiniteDimensional ℚ (SchemeBetti.Cohomology V.map 0) := finite_betti_zero V.map V.dim hc
  exact V.comparison_bijective 0

/-- The projective version has no supplied topological separation or
countability hypotheses. Only the genuine geometric inputs remain. -/
theorem statement_of_traces_and_periods
    (A : ∀ (V : Variety) (p : ℕ), p < V.dim → LocalData V.map V.dim p)
    (paths : ∀ V : Variety, ComponentPaths V.map)
    (tests : ∀ (V : Variety) (p : ℕ) (h : p < V.dim),
      PeriodTest V.map V.dim p (A V p h).traces) :
    Statement (fromLocalData A) :=
  statement_of_local_data A paths (fun V ↦ V.t2Space) (fun V ↦ V.secondCountable) tests

end HodgeConjecture.GeometricHodge
