module

public import HodgeConjecture.Realization.GeometricCycleZeroLift
public import HodgeConjecture.Realization.GeometricAboveDimension
public import HodgeConjecture.Realization.GeometricPeriodTests

/-!
# The geometric target from supported local data and rational periods

Only codimensions in the interval [1,d] need local trace and residue data.
The rank test is a separate hypothesis about Betti vectors and their images
modulo the filtered piece. No global map on Chow, surjectivity hypothesis or
assertion of the Hodge conjecture is part of the input.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GeometricHodge

open AlgebraicGeometry CategoryTheory SchemeCycles AmbientCycleClass

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType f] [IsNoetherian X]

/-- All codimensions on a smooth zero-dimensional scheme, including the empty scheme. -/
def zeroDimensionalCycle [SmoothOfRelativeDimension 0 f] :
    ∀ p, Chow f 0 p →ₗ[ℚ] Betti f p
  | 0 => componentCycleZero f 0
  | _ + 1 => 0

theorem at_zeroDimensional [SmoothOfRelativeDimension 0 f] (p : ℕ) :
    At f 0 p (zeroDimensionalCycle f p) := by
  cases p with
  | zero => exact at_zero_dim_zero f
  | succ p =>
    let := finite_points_zero f
    let := discrete_points_zero f
    exact at_of_dim_lt (Nat.zero_lt_succ p) _

/-- Local inputs at codimension p+1. A classical construction must normalize
the traces by the complex orientations of the smooth strata. -/
structure LocalData (d p : ℕ) where
  traces : PositiveTraces f d p
  lower : LowerVanishing f (grading f) ((d : ℤ) - (p + 1 : ℕ)) (2 * (p + 1))
  residues : HasComponentResidues f (grading f) ((d : ℤ) - (p + 1 : ℕ)) (2 * p + 1)
    (units f _ _ _ traces)

variable (d p : ℕ) [SmoothOfRelativeDimension d f]

/-- A separate finite rank test involving only the traces, Betti vectors
and the holomorphic filtration. No Chow quotient occurs in these tests. -/
structure PeriodTest (e : PositiveTraces f d p) where
  finite : FiniteDimensional ℚ (Betti f (p + 1))
  r : ℕ
  s : ℕ
  support : Fin r → IntegralClosedSubscheme X
  degree : ∀ i, supportDegree (grading f) (support i) = (d : ℤ) - (p + 1 : ℕ)
  independent : LinearIndependent ℚ (fun i ↦ orientation f d p e (support i) (degree i))
  type : ∀ i, period f d (p + 1) (orientation f d p e (support i) (degree i)) = 0
  vectors : Fin s → Betti f (p + 1)
  periods : LinearIndependent ℚ (period f d (p + 1) ∘ vectors)
  bound : Module.finrank ℚ (Betti f (p + 1)) ≤ r + s

/-- The component map, the positive-codimension maps and the uniquely
possible maps in negative Chow dimension form one graded family. -/
def fromLocalData (A : ∀ (V : Variety) (p : ℕ), p < V.dim → LocalData V.map V.dim p) :
    CycleMaps := fun V q ↦
  match q with
  | 0 => componentCycleZero V.map V.dim
  | p + 1 =>
    if h : p < V.dim then
      let a := A V p h
      orientedCycle V.map V.dim p a.traces a.lower a.residues
    else 0

/-- A sufficient criterion for the universal geometric target. Verification
of the hypotheses for general smooth projective varieties remains open. -/
theorem statement_of_local_data
    (A : ∀ (V : Variety) (p : ℕ), p < V.dim → LocalData V.map V.dim p)
    (paths : ∀ V : Variety, ComponentPaths V.map)
    (hausdorff : ∀ V : Variety, T2Space (Scheme.ComplexPoints V.map))
    (countable : ∀ V : Variety, SecondCountableTopology (Scheme.ComplexPoints V.map))
    (tests : ∀ (V : Variety) (p : ℕ) (h : p < V.dim),
      PeriodTest V.map V.dim p (A V p h).traces) :
    Statement (fromLocalData A) := by
  intro V q
  cases q with
  | zero => exact at_zero_of_componentPaths V.map V.dim (paths V)
  | succ p =>
    by_cases h : p < V.dim
    · let t := tests V p h
      let := t.finite
      simp only [fromLocalData, dite_eq_left h]
      exact at_of_periods V.map V.dim p _ _ _ t.support t.degree t.vectors
        t.independent t.type t.periods (by simpa using t.bound)
    · let := hausdorff V
      let := countable V
      exact at_of_dim_lt (Nat.lt_succ_of_le (not_lt.mp h)) _

end HodgeConjecture.GeometricHodge
