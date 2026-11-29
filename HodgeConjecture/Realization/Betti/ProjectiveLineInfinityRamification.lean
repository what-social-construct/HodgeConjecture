module

public import HodgeConjecture.Realization.Betti.ProjectiveLineInfinityGysin
public import HodgeConjecture.Realization.Betti.ProjectiveLineSquarePullback
public import HodgeConjecture.Realization.Betti.Examples.ComplexSquareThom

@[expose] public section

/-!
# Actual local ramification at infinity for the original square cover

The original reciprocal scheme chart identifies the original square map with
the actual complex square. Its original relative cochain diagram, excision
and local Thom calculation give multiplicity two on infinity-supported H².
No absolute projective-line degree calculation determines this local map.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.ProjectiveLineInfinityRamification

open CategoryTheory HomologicalComplex Opposite Simplicial
open ProjectiveLineComplexPoints ProjectiveLineAnalyticCover

abbrev space : TopCat := TopCat.of Point
abbrev pointMap := ProjectiveLineSquarePullback.pointMap
abbrev complement := ProjectiveLineInfinityGysin.second
abbrev SupportedH2 := ProjectiveLineInfinityGysin.SupportedH2

theorem pairCondition : complement ≤ complement.preimage (TopCat.toSSet.map pointMap) :=
  RelativeCochains.subsetCondition pointMap finiteOpen finiteOpen
    ProjectiveLineSquarePullback.mapsTo_finiteOpen

/-- The original relative kernel pullback of the actual square. -/
def relativePullback : RelativeCochains.complex complement ⟶ RelativeCochains.complex complement :=
  RelativeCochains.pullback (TopCat.toSSet.map pointMap) pairCondition

def supportedPull (n : ℕ) : RelativeCochains.Cohomology complement n ⟶
    RelativeCochains.Cohomology complement n := homologyMap relativePullback n

theorem supportedPull_forget (n : ℕ) :
    supportedPull n ≫ RelativeCochains.forget complement n =
      RelativeCochains.forget complement n ≫ SingularCochains.cohomologyPullback pointMap n :=
  RelativeCochains.cohomologyPullback_forget (TopCat.toSSet.map pointMap) pairCondition n

/-- The actual original Y chart, not a chosen absolute cohomology coordinate. -/
abbrev chartMap := ProjectiveLineInfinityGysin.normalChartMap 1

theorem chartPoint_naturality (z : ℂ) :
    ProjectiveLineInfinityGysin.normalChartPoint 1 (z ^ 2) =
      ProjectiveLineSquarePullback.pointSquare
        (ProjectiveLineInfinityGysin.normalChartPoint 1 z) := by
  have hc (w : ℂ) : ProjectiveLineInfinityGysin.normalChartPoint 1 w = reciprocal w := by
    simpa only [Units.val_one, one_mul] using
      ProjectiveLineInfinityGysin.normalChartPoint_reciprocal 1 w
  exact (hc (z ^ 2)).trans
    ((ProjectiveLineSquarePullback.pointSquare_reciprocal z).symm.trans
      (congrArg ProjectiveLineSquarePullback.pointSquare (hc z).symm))

theorem chartMap_naturality :
    ComplexSquareThom.squareMap ≫ chartMap = chartMap ≫ pointMap := by
  ext z : 1
  exact chartPoint_naturality z

abbrev chartPullback := ProjectiveLineInfinityGysin.chartPullback 1
abbrev chartComparison (n : ℕ) := ProjectiveLineInfinityGysin.chartComparison 1 n

/-- Naturality already holds on original vanishing cochain functions. -/
theorem relativePullback_chart :
    relativePullback ≫ chartPullback = chartPullback ≫ ComplexSquareThom.localRelativePullback := by
  have h : TopCat.toSSet.map chartMap ≫ TopCat.toSSet.map pointMap =
      TopCat.toSSet.map ComplexSquareThom.squareMap ≫ TopCat.toSSet.map chartMap := by
    rw [← Functor.map_comp, ← Functor.map_comp, chartMap_naturality]
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  funext σ
  change φ.val ((TopCat.toSSet.map chartMap ≫ TopCat.toSSet.map pointMap).app (op ⦋n⦌) σ) =
    φ.val ((TopCat.toSSet.map ComplexSquareThom.squareMap ≫
      TopCat.toSSet.map chartMap).app (op ⦋n⦌) σ)
  rw [h]

theorem chartComparison_naturality (n : ℕ) :
    supportedPull n ≫ (chartComparison n).hom =
      (chartComparison n).hom ≫ ComplexSquareThom.localPull n := by
  rw [ProjectiveLineInfinityGysin.chartComparison_hom]
  change homologyMap relativePullback n ≫ homologyMap chartPullback n =
    homologyMap chartPullback n ≫ homologyMap ComplexSquareThom.localRelativePullback n
  rw [← homologyMap_comp, ← homologyMap_comp, relativePullback_chart]

/-- The original local Thom calculation forces weight two at the actual infinity branch. -/
theorem supportedPull_square (z : SupportedH2) : supportedPull 2 z = (2 : ℚ) • z := by
  apply (ModuleCat.mono_iff_injective (chartComparison 2).hom).mp inferInstance
  have h := congrArg (fun f ↦ f z) (chartComparison_naturality 2)
  change (chartComparison 2).hom (supportedPull 2 z) =
    ComplexSquareThom.localPull 2 ((chartComparison 2).hom z) at h
  rw [ComplexSquareThom.localPull_square] at h
  simpa only [map_smul] using h

theorem supportedPull_thomClass :
    supportedPull 2 (ProjectiveLineInfinityGysin.supportedThomClass 1) =
      (2 : ℚ) • ProjectiveLineInfinityGysin.supportedThomClass 1 := supportedPull_square _

theorem supportedGysin_pullback (u : ℂˣ) (z : ProjectiveLineInfinityGysin.PointH0) :
    supportedPull 2 (ProjectiveLineInfinityGysin.supportedGysin u z) =
      (2 : ℚ) • ProjectiveLineInfinityGysin.supportedGysin u z := supportedPull_square _

/-- Forgetting the local supported calculation gives the corresponding absolute comparison. -/
theorem gysin_pullback (u : ℂˣ) (z : ProjectiveLineInfinityGysin.PointH0) :
    SingularCochains.cohomologyPullback pointMap 2 (ProjectiveLineInfinityGysin.gysin u z) =
      (2 : ℚ) • ProjectiveLineInfinityGysin.gysin u z := by
  have h := congrArg (fun f ↦ f (ProjectiveLineInfinityGysin.supportedGysin u z))
    (supportedPull_forget 2)
  change RelativeCochains.forget complement 2
      (supportedPull 2 (ProjectiveLineInfinityGysin.supportedGysin u z)) =
    SingularCochains.cohomologyPullback pointMap 2 (ProjectiveLineInfinityGysin.gysin u z) at h
  rw [supportedGysin_pullback, map_smul] at h
  exact h.symm

end HodgeConjecture.ProjectiveLineInfinityRamification

end
