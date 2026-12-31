module

public import HodgeConjecture.Realization.DeRham.AnalyticComparisonRankOne
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The comparison on filtered pieces and the remaining purity tests

The original comparison sends each pulled-back filtration step onto
the image of holomorphic truncation. For weight 2p only the p pairs
starting at steps 1 through p need to be tested for opposition.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GeometricHodge

open AlgebraicGeometry CategoryTheory RationalComplexification
open scoped Manifold ContDiff

attribute [local instance] HasDerivedCategory.standard

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) (d p : ℕ) [SmoothOfRelativeDimension d f]
  [T2Space (Scheme.ComplexPoints f)] [SecondCountableTopology (Scheme.ComplexPoints f)]
  [FiniteDimensional ℚ (Betti f p)]

/-- The map used by the geometric statement, on each filtered piece. -/
theorem comparison_filtration (q : ℤ) :
    (filtration f d p q).map
        (Scheme.ComplexPoints.holomorphicBettiComparison (x := f) d (2 * p)) =
      HypercohomologyFiltration.filtration
        (SheafHypercohomology.globalSections ℂ (SchemeBetti.space f))
        (HolomorphicAtlas.complex (Fin d → ℂ) (Scheme.ComplexPoints f))
        ((2 * p : ℕ) : ℤ) q.toNat := by
  unfold filtration
  exact Submodule.map_comap_eq_of_surjective
    (Scheme.ComplexPoints.holomorphicBettiComparison_bijective (f := f) d (2 * p)).2 _

private def conjugateOrder (H : Type) [AddCommGroup H] [Module ℚ H] :
    Submodule ℂ (Space H) ≃o Submodule ℂ (Space H) where
  toFun := conjugateSubmodule H
  invFun := conjugateSubmodule H
  left_inv := conjugateSubmodule_involutive H
  right_inv := conjugateSubmodule_involutive H
  map_rel_iff' := by
    intro U V
    constructor
    · intro h x hx
      have ht : conjugation H x ∈ conjugateSubmodule H U := by simpa
      simpa using h ht
    · exact fun h _ hx ↦ h hx

/-- Only intermediate degrees are inputs. The disjointness and dimension
bound involve no cycle map. -/
structure OppositionTests : Prop where
  disjoint : ∀ q : ℤ, 1 ≤ q → q ≤ p →
    Disjoint (filtration f d p q)
      (conjugateSubmodule _ (filtration f d p (2 * (p : ℤ) + 1 - q)))
  dimension : ∀ q : ℤ, 1 ≤ q → q ≤ p →
    Module.finrank ℂ (Space (Betti f p)) ≤
      Module.finrank ℂ (filtration f d p q) +
      Module.finrank ℂ (conjugateSubmodule _ (filtration f d p (2 * (p : ℤ) + 1 - q)))

theorem opposed_of_tests (h : OppositionTests f d p) (q : ℤ) :
    IsCompl (filtration f d p q)
      (conjugateSubmodule _ (filtration f d p (2 * (p : ℤ) + 1 - q))) := by
  have half (i : ℤ) (hi : i ≤ p) :
      IsCompl (filtration f d p i)
        (conjugateSubmodule _ (filtration f d p (2 * (p : ℤ) + 1 - i))) := by
    by_cases hl : i ≤ 0
    · rw [filtration_eq_top_of_nonpos f d p hl, filtration_eq_bot_above f d p (by omega),
        conjugateSubmodule_bot]
      exact isCompl_top_bot
    have h₁ : 1 ≤ i := by omega
    exact (Submodule.isCompl_iff_disjoint _ _ (h.dimension i h₁ hi)).mpr (h.disjoint i h₁ hi)
  by_cases hq : q ≤ p
  · exact half q hq
  have hx := (half (2 * (p : ℤ) + 1 - q) (by omega)).symm.map (conjugateOrder (Betti f p))
  rw [show 2 * (p : ℤ) + 1 - (2 * (p : ℤ) + 1 - q) = q by omega] at hx
  change IsCompl (conjugateSubmodule _ (conjugateSubmodule _ (filtration f d p q))) _ at hx
  rw [conjugateSubmodule_involutive] at hx
  exact hx

/-- The pure structure uses the existing filtration and tensor conjugation. -/
def pureOfTests (h : OppositionTests f d p) :
    PureRationalHodgeStructure (Betti f p) (2 * (p : ℤ)) where
  finiteDimensional := inferInstance
  filtration := filtration f d p
  antitone := filtration_antitone f d p
  exhaustive := ⟨0, filtration_zero f d p⟩
  separated := ⟨2 * (p : ℤ) + 1, filtration_eq_bot_above f d p (by omega)⟩
  opposed := opposed_of_tests f d p h

theorem mem_piece_iff (h : OppositionTests f d p) (x : Betti f p) :
    embedding _ x ∈ (pureOfTests f d p h).piece p p ↔ x ∈ hodgeClasses f d p :=
  (PureRationalHodgeStructure.mem_rationalHodgeClasses p (pureOfTests f d p h) x).symm

end HodgeConjecture.GeometricHodge
