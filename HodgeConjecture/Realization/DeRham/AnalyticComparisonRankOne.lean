module

public import HodgeConjecture.Realization.DeRham.AnalyticCoefficientProjection
public import HodgeConjecture.Realization.Betti.SingularPathConnected
public import HodgeConjecture.Realization.DeRham.HypercohomologyBounds
public import HodgeConjecture.Realization.GeometricHodgeStatement

/-!
# The intrinsic analytic comparison in Betti rank one

On a path-connected manifold the singular degree-zero group is canonically
rational. The comparison in degree zero is therefore bijective, and the
filtration test on rational classes is automatic even without connectedness.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

namespace HodgeConjecture.AnalyticBettiComparison

variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [StronglyLocallyContractibleSpace M]
  [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]

attribute [local instance] HasDerivedCategory.standard

/-- The actual tensor comparison is invertible in every degree with Betti number one. -/
theorem complexComparison_bijective_of_finrank_one (n : ℕ)
    (h : Module.finrank ℚ (SingularCochains.Cohomology (TopCat.of M) n) = 1) :
    Function.Bijective (complexComparison E M n) := by
  have : FiniteDimensional ℚ (SingularCochains.Cohomology (TopCat.of M) n) :=
    .of_finrank_eq_succ h
  exact complexComparison_bijective E M n

/-- On a path-connected manifold the rational degree-zero computation supplies the rank. -/
theorem complexComparison_zero_bijective [PathConnectedSpace M] :
    Function.Bijective (complexComparison E M 0) := by
  let a : M := Classical.arbitrary M
  let e := (SingularCochains.cohomologyZeroIso M).toLinearEquiv.trans
    (SingularDegreeZero.equivConstants M a).toLinearEquiv
  exact complexComparison_bijective_of_finrank_one E M 0 (e.finrank_eq.trans (Module.finrank_self ℚ))

end HodgeConjecture.AnalyticBettiComparison

namespace AlgebraicGeometry.Scheme.ComplexPoints

open HodgeConjecture

variable {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)} (d : ℕ) [SmoothOfRelativeDimension d f]
  [T2Space (ComplexPoints f)]
  [SecondCountableTopology (ComplexPoints f)]

/-- Scheme form of the rank-one comparison for the map in the Hodge filtration. -/
theorem holomorphicBettiComparison_bijective_of_finrank_one (n : ℕ)
    (h : Module.finrank ℚ (SchemeBetti.Cohomology f n) = 1) :
    Function.Bijective (holomorphicBettiComparison (x := f) d n) := by
  have : LocallyCompactSpace (ComplexPoints f) := ChartedSpace.locallyCompactSpace (Fin d → ℂ) _
  let : StronglyLocallyContractibleSpace (ComplexPoints f) := stronglyLocallyContractibleSpace d
  exact AnalyticBettiComparison.complexComparison_bijective_of_finrank_one
    (Fin d → ℂ) (ComplexPoints f) n h

/-- The original scheme comparison in degree zero is an isomorphism on a
path-connected point space. -/
theorem holomorphicBettiComparison_zero_bijective [PathConnectedSpace (ComplexPoints f)] :
    Function.Bijective (holomorphicBettiComparison (x := f) d 0) := by
  have : LocallyCompactSpace (ComplexPoints f) := ChartedSpace.locallyCompactSpace (Fin d → ℂ) _
  let : StronglyLocallyContractibleSpace (ComplexPoints f) := stronglyLocallyContractibleSpace d
  exact AnalyticBettiComparison.complexComparison_zero_bijective (Fin d → ℂ) (ComplexPoints f)

end AlgebraicGeometry.Scheme.ComplexPoints

namespace HodgeConjecture.GeometricHodge

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) (d : ℕ) [SmoothOfRelativeDimension d f]

/-- The whole holomorphic complex starts in degree zero. -/
@[simp] theorem filtration_zero (p : ℕ) : filtration f d p 0 = ⊤ := by
  simp [filtration]

/-- Every rational degree-zero Betti class passes the intrinsic filtration test.
This holds even when the complex point space has multiple components. -/
@[simp] theorem hodgeClasses_zero : hodgeClasses f d 0 = ⊤ := by
  apply top_unique
  intro α _
  simp [hodgeClasses, HodgeFiltration.mem_rationalHodgeClasses_iff]

attribute [local instance] HasDerivedCategory.standard

/-- The filtration is decreasing since inclusion of truncated complexes
factors through earlier truncations. -/
theorem filtration_antitone (p : ℕ) : Antitone (filtration f d p) := by
  intro i j hij
  exact Submodule.comap_mono (HypercohomologyFiltration.filtration_antitone
    (SheafHypercohomology.globalSections ℂ (SchemeBetti.space f))
    (HolomorphicAtlas.complex (Fin d → ℂ) (Scheme.ComplexPoints f)) ((2 * p : ℕ) : ℤ)
    (Int.toNat_le_toNat hij))

theorem filtration_eq_top_of_nonpos (p : ℕ) {i : ℤ} (hi : i ≤ 0) : filtration f d p i = ⊤ :=
  top_unique ((filtration_zero f d p).symm.le.trans (filtration_antitone f d p hi))

variable [T2Space (Scheme.ComplexPoints f)]
  [SecondCountableTopology (Scheme.ComplexPoints f)]

/-- Pulling the zero filtration step back along the original comparison
still gives zero, by injectivity on the full tensor product. -/
theorem filtration_eq_bot_above (p : ℕ) {i : ℤ} (hi : (2 * p : ℕ) < i) :
    filtration f d p i = ⊥ := by
  unfold filtration
  rw [HypercohomologyFiltration.filtration_eq_bot_of_lt _ _ _ _ (by omega)]
  exact LinearMap.ker_eq_bot.mpr
    (Scheme.ComplexPoints.holomorphicBettiComparison_injective (f := f) d (2 * p))

/-- In degree zero the intrinsic geometric filtration gives a pure Hodge
structure of type (0,0) on every finite-dimensional rational H⁰. -/
def pureZero [FiniteDimensional ℚ (Betti f 0)] : PureRationalHodgeStructure (Betti f 0) 0 where
  finiteDimensional := inferInstance
  filtration := filtration f d 0
  antitone := filtration_antitone f d 0
  exhaustive := ⟨0, filtration_zero f d 0⟩
  separated := ⟨1, filtration_eq_bot_above f d 0 (by decide)⟩
  opposed i := by
    by_cases h : i ≤ 0
    · rw [filtration_eq_top_of_nonpos f d 0 h, filtration_eq_bot_above f d 0 (by omega),
        RationalComplexification.conjugateSubmodule_bot]
      exact isCompl_top_bot
    · rw [filtration_eq_bot_above f d 0 (by omega), filtration_eq_top_of_nonpos f d 0 (by omega),
        RationalComplexification.conjugateSubmodule_top]
      exact isCompl_bot_top

end HodgeConjecture.GeometricHodge
