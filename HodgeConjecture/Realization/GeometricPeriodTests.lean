module

public import HodgeConjecture.LinearAlgebra.PeriodDetection
public import HodgeConjecture.Realization.GeometricHodgeStatement
public import HodgeConjecture.Realization.OrientedCycleClass

/-!
# Periods and supported orientations in positive codimension

Independent periods give an upper bound on the rational Hodge dimension.
Independent absolute orientations passing the test supply the matching
lower bound. Descent to Chow uses local residue equations separately.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GeometricHodge

open AlgebraicGeometry CategoryTheory SchemeCycles AmbientCycleClass OpenCycleClass
open LinearMap

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) (d p : ℕ) [SmoothOfRelativeDimension d f]

/-- The rational period test uses the pullback of the holomorphic filtration. -/
def period :=
  ((filtration f d p p).restrictScalars ℚ).mkQ.comp
    (RationalComplexification.embedding (Betti f p))

theorem ker_period : ker (period f d p) = hodgeClasses f d p := by
  ext x
  rw [mem_ker, hodgeClasses, HodgeFiltration.mem_rationalHodgeClasses_iff]
  exact Submodule.Quotient.mk_eq_zero ((filtration f d p p).restrictScalars ℚ)

variable {I J : Type*} [Fintype I] [Fintype J]

/-- No Chow map occurs in detection. Independence of the measured periods
is over the rationals even though the filtration is complex. -/
theorem detect_by_periods [FiniteDimensional ℚ (Betti f p)]
    {u : I → Betti f p} (v : J → Betti f p)
    (hu : LinearIndependent ℚ u) (hz : ∀ i, period f d p (u i) = 0)
    (hv : LinearIndependent ℚ (period f d p ∘ v))
    (hd : Module.finrank ℚ (Betti f p) ≤ Fintype.card I + Fintype.card J)
    (T : I → Module.End ℚ (Betti f p)) (ht : ∀ i, T i (u i) = -u i)
    (φ : Module.Dual ℚ (Betti f p)) (hf : ∀ i, φ.comp (T i) = φ) :
    ∀ x ∈ hodgeClasses f d p, φ x = 0 := by
  rw [← ker_period]
  exact fun _ hx ↦ PeriodDetection.detect (period f d p) v hu hz hv hd T ht φ hf hx

variable [LocallyOfFiniteType f] [IsNoetherian X]

abbrev grading := DimensionFunction.ofLocallyOfFiniteType ℂ X f

abbrev PositiveTraces := Traces f (grading f) ((d : ℤ) - (p + 1 : ℕ)) (2 * (p + 1))

variable (e : PositiveTraces f d p)
  (hm : LowerVanishing f (grading f) ((d : ℤ) - (p + 1 : ℕ)) (2 * (p + 1)))
  (hr : HasComponentResidues f (grading f) ((d : ℤ) - (p + 1 : ℕ)) (2 * p + 1)
    (units f _ _ _ e))

/-- Descent of the supported units at positive codimension p + 1. -/
def orientedCycle : Chow f d (p + 1) →ₗ[ℚ] Betti f (p + 1) :=
  ofTraces f (grading f) ((d : ℤ) - (p + 1 : ℕ)) (2 * p + 1) e hm hr

omit [SmoothOfRelativeDimension d f] in
theorem orientedCycle_support :
    RespectsSupports f (grading f) ((d : ℤ) - (p + 1 : ℕ)) (2 * (p + 1))
      (orientedCycle f d p e hm hr) :=
  ofTraces_respectsSupports f _ _ (2 * p + 1) e hm hr

def orientation (W : IntegralClosedSubscheme X)
    (h : supportDegree (grading f) W = (d : ℤ) - (p + 1 : ℕ)) : Betti f (p + 1) :=
  absolute f _ _ _ (units f _ _ _ e) W h

/-- The rank test directly yields the fixed geometric statement. The two
families are given by integral supports and rational Betti vectors. -/
theorem at_of_periods [FiniteDimensional ℚ (Betti f (p + 1))]
    (W : I → IntegralClosedSubscheme X)
    (hw : ∀ i, supportDegree (grading f) (W i) = (d : ℤ) - (p + 1 : ℕ))
    (v : J → Betti f (p + 1))
    (hu : LinearIndependent ℚ (fun i ↦ orientation f d p e (W i) (hw i)))
    (hz : ∀ i, period f d (p + 1) (orientation f d p e (W i) (hw i)) = 0)
    (hv : LinearIndependent ℚ (period f d (p + 1) ∘ v))
    (hd : Module.finrank ℚ (Betti f (p + 1)) ≤ Fintype.card I + Fintype.card J) :
    At f d (p + 1) (orientedCycle f d p e hm hr) := by
  change hodgeClasses f d (p + 1) ≤ range (orientedCycle f d p e hm hr)
  rw [← ker_period, PeriodDetection.ker_eq_span _ v hu hz hv hd]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact ⟨fundamentalClass _ _ _ (hw i),
    ofTraces_fundamentalClass f _ _ (2 * p + 1) e hm hr _ (hw i)⟩

end HodgeConjecture.GeometricHodge
