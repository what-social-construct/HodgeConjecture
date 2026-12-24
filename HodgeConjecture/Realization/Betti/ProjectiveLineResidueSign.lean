module

public import HodgeConjecture.Realization.Betti.ProjectiveLineResidueRepresentatives
public import HodgeConjecture.Realization.Betti.Examples.ProjectiveLineReciprocal
public import HodgeConjecture.Realization.Betti.SingularSupportsPullback
public import HodgeConjecture.LinearAlgebra.InvolutionSplitting

/-!
# Coordinate exchange and the projected residue image on the projective line

The automorphism [x:y] ↦ [y:x] exchanges the two point supports 0 and ∞.
Its pushforward on rational Chow classes agrees with reciprocal pullback
on absolute H². Their common action fixes the entire projected residue
image. On the punctured overlap, reciprocal pullback on H¹ has sign −1.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace HodgeConjecture.ProjectiveLineResidueSign

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeCycles ProjectiveLineCycles
open ProjectiveLineComplexPoints ProjectiveLineBettiCohomology ProjectiveLineBettiCycleClass
open ProjectiveLineProjectedResidue ProjectiveLineReciprocal

local notation "δ" => dimensionFunction ℂ

/-- Exchange the two affine charts by the identity in their local coordinates. -/
def swapWithCharts :
    {f : projectiveLine ℂ ⟶ projectiveLine ℂ //
      ∀ i : (projectiveLineGluingData ℂ).J,
        (projectiveLineGluingData ℂ).ι i ≫ f =
          (projectiveLineGluingData ℂ).ι ⟨!i.down⟩} := by
  let D := projectiveLineGluingData ℂ
  have same : (projectiveLineInversionIso ℂ).inv = (projectiveLineInversionIso ℂ).hom := rfl
  have rev : projectiveLinePuncturedChart ℂ ≫ projectiveLineYChart ℂ =
      (projectiveLineInversionIso ℂ).hom ≫ projectiveLinePuncturedChart ℂ ≫
        projectiveLineXChart ℂ := by
    rw [← same, projectiveLineOverlap_compat, Iso.inv_hom_id_assoc]
  have fwd : projectiveLinePuncturedChart ℂ ≫ projectiveLineXChart ℂ =
      (projectiveLineInversionIso ℂ).inv ≫ projectiveLinePuncturedChart ℂ ≫
        projectiveLineYChart ℂ := by
    rw [same, projectiveLineOverlap_compat]
  refine ⟨Multicoequalizer.desc D.toGlueData.diagram _
    (fun i => D.ι ⟨!i.down⟩) ?_,
    fun i => Multicoequalizer.π_desc (I := D.toGlueData.diagram) _ _ _ i⟩
  intro a
  rcases a with ⟨⟨i⟩, ⟨j⟩⟩
  change D.f ⟨i⟩ ⟨j⟩ ≫ D.ι ⟨!i⟩ =
    D.t ⟨i⟩ ⟨j⟩ ≫ D.f ⟨j⟩ ⟨i⟩ ≫ D.ι ⟨!j⟩
  cases i <;> cases j
  · simp [D, projectiveLineGluingData, CategoryTheory.GlueData.ofGlueData',
      CategoryTheory.GlueData'.f', projectiveLineGluingData']
  · change D.f ⟨false⟩ ⟨true⟩ ≫ projectiveLineYChart ℂ =
      D.t ⟨false⟩ ⟨true⟩ ≫ D.f ⟨true⟩ ⟨false⟩ ≫ projectiveLineXChart ℂ
    simpa [D, projectiveLineGluingData, CategoryTheory.GlueData.ofGlueData',
      CategoryTheory.GlueData'.f', projectiveLineGluingData', projectiveLineXChart,
      projectiveLineYChart, projectiveLineXIndex, projectiveLineYIndex,
      CategoryTheory.eqToHom_refl, Category.id_comp, Category.comp_id,
      CategoryTheory.eqToHom_comp_iff, Category.assoc] using! rev
  · change D.f ⟨true⟩ ⟨false⟩ ≫ projectiveLineXChart ℂ =
      D.t ⟨true⟩ ⟨false⟩ ≫ D.f ⟨false⟩ ⟨true⟩ ≫ projectiveLineYChart ℂ
    simpa [D, projectiveLineGluingData, CategoryTheory.GlueData.ofGlueData',
      CategoryTheory.GlueData'.f', projectiveLineGluingData', projectiveLineXChart,
      projectiveLineYChart, projectiveLineXIndex, projectiveLineYIndex,
      CategoryTheory.eqToHom_refl, Category.id_comp, Category.comp_id,
      CategoryTheory.eqToHom_comp_iff, Category.assoc] using! fwd
  · simp [D, projectiveLineGluingData, CategoryTheory.GlueData.ofGlueData',
      CategoryTheory.GlueData'.f', projectiveLineGluingData']

def swap : projectiveLine ℂ ⟶ projectiveLine ℂ := swapWithCharts.1

@[reassoc]
theorem x_swap : projectiveLineXChart ℂ ≫ swap = projectiveLineYChart ℂ :=
  swapWithCharts.2 (projectiveLineXIndex ℂ)

@[reassoc]
theorem y_swap : projectiveLineYChart ℂ ≫ swap = projectiveLineXChart ℂ :=
  swapWithCharts.2 (projectiveLineYIndex ℂ)

theorem swap_twice : swap ≫ swap = 𝟙 _ := by
  apply (projectiveLineOpenCover ℂ).hom_ext
  rintro ⟨i⟩
  cases i
  · change projectiveLineXChart ℂ ≫ swap ≫ swap = projectiveLineXChart ℂ ≫ 𝟙 _
    rw [x_swap_assoc, y_swap, Category.comp_id]
  · change projectiveLineYChart ℂ ≫ swap ≫ swap = projectiveLineYChart ℂ ≫ 𝟙 _
    rw [y_swap_assoc, x_swap, Category.comp_id]

def coordinateSwap : projectiveLine ℂ ≅ projectiveLine ℂ := ⟨swap, swap, swap_twice, swap_twice⟩

theorem swap_over_base :
    swap ≫ (projectiveLine ℂ ↘ Spec (.of ℂ)) = (projectiveLine ℂ ↘ Spec (.of ℂ)) := by
  apply (projectiveLineOpenCover ℂ).hom_ext
  rintro ⟨i⟩
  cases i
  · change projectiveLineXChart ℂ ≫ swap ≫ _ = projectiveLineXChart ℂ ≫ _
    rw [x_swap_assoc, projectiveLineYChart_comp_structureMorphism,
      projectiveLineXChart_comp_structureMorphism]
  · change projectiveLineYChart ℂ ≫ swap ≫ _ = projectiveLineYChart ℂ ≫ _
    rw [y_swap_assoc, projectiveLineXChart_comp_structureMorphism,
      projectiveLineYChart_comp_structureMorphism]

/-- On complex points the scheme automorphism induces the reciprocal homeomorphism. -/
theorem reciprocal_is_swap (p : Point) :
    schemeMorphism (reciprocalMap p) = schemeMorphism p ≫ coordinateSwap.hom := by
  rcases finite_or_infinity p with ⟨a,rfl⟩|rfl
  · rw [reciprocalMap_finite]
    change affineMorphism (AffineLineComplexPoints.evalPoint a) ≫ projectiveLineYChart ℂ =
      (affineMorphism (AffineLineComplexPoints.evalPoint a) ≫ projectiveLineXChart ℂ) ≫ swap
    rw [Category.assoc, x_swap]
  · rw [reciprocalMap_infinity]
    change affineMorphism (AffineLineComplexPoints.evalPoint 0) ≫ projectiveLineXChart ℂ =
      (affineMorphism (AffineLineComplexPoints.evalPoint 0) ≫ projectiveLineYChart ℂ) ≫ swap
    rw [Category.assoc, y_swap]

theorem swap_infinity :
    coordinateSwap.hom.base (projectiveLineInfinity ℂ) = projectiveLineZero ℂ :=
  congrArg (fun f : Spec (.of (Polynomial ℂ)) ⟶ projectiveLine ℂ ↦ f (affineLineOrigin ℂ)) y_swap

theorem swap_nongeneric {x : projectiveLine ℂ} (hx : x ≠ genericPoint (projectiveLine ℂ)) :
    coordinateSwap.hom.base x ≠ genericPoint (projectiveLine ℂ) := by
  intro h
  exact hx (coordinateSwap.hom.isOpenEmbedding.injective
    (h.trans (genericPoint_eq_of_isOpenImmersion coordinateSwap.hom).symm))

theorem swap_degree (W : IntegralClosedSubscheme (projectiveLine ℂ)) :
    supportDegree δ (closedImageSubscheme coordinateSwap.hom W) = supportDegree δ W := by
  rw [supportDegree, supportDegree, ambientGenericPoint_closedImageSubscheme]
  by_cases h : ambientGenericPoint W = genericPoint (projectiveLine ℂ)
  · rw [h, genericPoint_eq_of_isOpenImmersion coordinateSwap.hom]
  · rw [dimensionFunction_eq_zero_of_ne_genericPoint ℂ _ (swap_nongeneric h),
      dimensionFunction_eq_zero_of_ne_genericPoint ℂ _ h]

/-- Pushforward along the scheme involution on the original rational Chow group. -/
def chowSwap : Module.End ℚ (RationalChowGroup δ 0) :=
  rationalChowClosedImmersionPushforward δ δ coordinateSwap.hom swap_degree 0

theorem chowSwap_point (x : projectiveLine ℂ) (hx : x ≠ genericPoint (projectiveLine ℂ)) :
    chowSwap (rationalClassMap δ 0 (pointCycle ℂ ℚ x hx)) =
      rationalClassMap δ 0 (pointCycle ℂ ℚ (coordinateSwap.hom.base x) (swap_nongeneric hx)) := by
  rw [chowSwap, rationalChowClosedImmersionPushforward_classMap]
  apply congrArg (rationalClassMap δ 0)
  apply Subtype.ext
  change closedImmersionPushforward ℚ coordinateSwap.hom
    (fundamentalCycle ℚ (pointSupport (projectiveLine ℂ) x)) =
    fundamentalCycle ℚ (pointSupport (projectiveLine ℂ) (coordinateSwap.hom.base x))
  rw [closedImmersionPushforward_fundamentalCycle, closedImage_pointSupport]

theorem chowSwap_infinity : chowSwap rationalInfinityClass = rationalInfinityClass := by
  apply cycleClass_injective
  rw [cycleClass_infinity, rationalInfinityClass, Infinity.rationalClass,
    chowSwap_point, cycleClass_pointCycle]

theorem chowSwap_apply (z : RationalChowGroup δ 0) : chowSwap z = z := by
  rw [eq_degree_smul_infinity z, map_smul, chowSwap_infinity]

variable {p q : Point} (hpq : p ≠ q)

/-- Restrict reciprocal pullback on H² to the projected residue image. -/
def residueSwap : Module.End ℚ (LinearMap.range (projection hpq)) :=
  ((SingularCochains.cohomologyPullback reciprocalMap 2).hom.comp
    (LinearMap.range (projection hpq)).subtype).codRestrict _
      (fun _ ↦ projection_surjective hpq _)

theorem residueSwap_apply (u : LinearMap.range (projection hpq)) : residueSwap hpq u = u :=
  Subtype.ext (cohomologyPullback_reciprocal_apply u.val)

theorem chowResidue_swap (z : RationalChowGroup δ 0) :
    chowResidueEquiv hpq (chowSwap z) = residueSwap hpq (chowResidueEquiv hpq z) := by
  rw [chowSwap_apply, residueSwap_apply]

theorem residueSwap_sign : InvolutionSplitting.sign (residueSwap hpq) = 0 := by
  apply LinearMap.ext
  intro u
  rw [InvolutionSplitting.sign_apply, residueSwap_apply, sub_self, smul_zero, LinearMap.zero_apply]

theorem residueSwap_average : InvolutionSplitting.average (residueSwap hpq) = 1 := by
  simpa only [residueSwap_sign, add_zero] using InvolutionSplitting.sum (residueSwap hpq)

open SingularSupports

/-- The normal-chart Gysin orientation of a point, before forgetting support. -/
def pointLift (p : Point) : Supported Point {p} 2 :=
  ProjectiveLineSupportedPoint.supportedGysin p (ProjectiveLineSupportedPoint.pointUnit p)

theorem forget_pointLift (p : Point) : forget Point {p} 2 (pointLift p) = coverGenerator :=
  ProjectiveLineSupportedPoint.gysin_pointUnit p

theorem unique_pointLift (u : Supported Point {p} 2)
    (hu : forget Point {p} 2 u = coverGenerator) : u = pointLift p := by
  obtain ⟨a,rfl⟩ := (ProjectiveLineSupportedPoint.supportedGysin_bijective p).surjective u
  change ProjectiveLineSupportedPoint.gysin p a = coverGenerator at hu
  have h := congrArg h2Equiv hu
  rw [ProjectiveLineSupportedPoint.gysin_apply, map_smul, h2Equiv_coverGenerator,
    smul_eq_mul, mul_one] at h
  rw [SingularFiniteSupport.point_eq_smul_unit p a, h, one_smul]
  rfl

theorem preimage_point {p q : Point} (h : reciprocalMap q = p) :
    reciprocalMap ⁻¹' ({p} : Set Point) ⊆ {q} := by
  intro z hz
  exact reciprocalMap_involutive.injective ((Set.mem_singleton_iff.mp hz).trans h.symm)

/-- Coordinate exchange transports the positive point orientation even with support. -/
theorem pullback_pointLift (h : reciprocalMap q = p) :
    SingularSupportsPullback.pullback reciprocalMap (preimage_point h) 2
      (pointLift p) = pointLift q := by
  apply unique_pointLift
  rw [← LinearMap.comp_apply, SingularSupportsPullback.pullback_forget,
    LinearMap.comp_apply, forget_pointLift]
  exact cohomologyPullback_reciprocal_apply _

/-- For 0 and ∞ the two opposite local coefficients give an actual
boundary whose first projection realizes the nonzero Chow generator. -/
theorem zero_infinity_residue :
    ∃ b, residue Point ({finite 0} ∪ {infinity}) 1 b =
      disjointSupportEquiv Point isClosed_singleton isClosed_singleton
        (Set.disjoint_singleton.mpr (finite_ne_infinity 0)) 2
          (pointLift (finite 0), -SingularSupportsPullback.pullback reciprocalMap
            (preimage_point reciprocalMap_infinity) 2 (pointLift (finite 0))) ∧
      projection (finite_ne_infinity 0) b = cycleClass rationalInfinityClass ∧
      projection (finite_ne_infinity 0) b ≠ 0 := by
  rw [pullback_pointLift reciprocalMap_infinity]
  let e := disjointSupportEquiv Point isClosed_singleton isClosed_singleton
    (Set.disjoint_singleton.mpr (finite_ne_infinity 0)) 2
  have h : forget Point ({finite 0} ∪ {infinity}) 2
      (e (pointLift (finite 0), -pointLift infinity)) = 0 := by
    unfold e
    rw [forget_disjointSupportEquiv]
    change forget Point {finite 0} 2 (pointLift (finite 0)) +
      forget Point {infinity} 2 (-pointLift infinity) = 0
    rw [map_neg, forget_pointLift, forget_pointLift, add_neg_cancel]
  obtain ⟨b,hb⟩ := (exists_residue_iff Point ({finite 0} ∪ {infinity}) 1 _).mpr h
  have hg : projection (finite_ne_infinity 0) b = coverGenerator := by
    change forget Point {finite 0} 2
      (e.symm (residue Point ({finite 0} ∪ {infinity}) 1 b)).1 = coverGenerator
    rw [hb, e.symm_apply_apply]
    exact forget_pointLift _
  exact ⟨b,hb,hg.trans cycleClass_infinity.symm,fun hz ↦ coverGenerator_ne_zero (hg.symm.trans hz)⟩

end HodgeConjecture.ProjectiveLineResidueSign
