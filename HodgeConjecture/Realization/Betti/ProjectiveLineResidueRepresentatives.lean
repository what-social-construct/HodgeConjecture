module

public import HodgeConjecture.Realization.Betti.ProjectiveLineProjectedResidue
public import HodgeConjecture.Cycles.UFDPrincipalDivisor
public import HodgeConjecture.Cycles.ChowLocalization
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Unique rational Chow representatives of projected residues on the projective line

The affine chart has zero Chow group of points by unique factorization.
Localization therefore expresses every rational Chow class as a multiple
of the point at infinity, and the degree reads off that multiple. For
two distinct points the projected residue image is all of singular H².
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace HodgeConjecture.ProjectiveLineProjectedResidue

open AlgebraicGeometry CategoryTheory SchemeCycles ProjectiveLineCycles
open ProjectiveLineComplexPoints ProjectiveLineBettiCohomology ProjectiveLineBettiCycleClass
open TensorProduct

local notation "δ" => dimensionFunction ℂ
local notation "j" => projectiveLineXChart ℂ

/-- Every integral point cycle on the affine chart is principal modulo
the actual principal relations in the grading induced from the line. -/
theorem affine_principalRelations :
    principalRelations (DimensionFunction.comapOpenImmersion δ j) 0 = ⊤ := by
  let d := DimensionFunction.comapOpenImmersion δ j
  have hdeg : d (genericPoint (Spec (.of (Polynomial ℂ)))) - 1 = 0 := by
    change δ ((j).base (genericPoint (Spec (.of (Polynomial ℂ))))) - 1 = 0
    rw [projectiveLineXChart_genericPoint_eq, dimensionFunction_genericPoint, sub_self]
  have hle : cyclesOfDegree ℤ d 0 ≤
      (principalRelations d 0).map (cyclesOfDegree ℤ d 0).subtype := by
    change Finsupp.supported ℤ ℤ {W | supportDegree d W = 0} ≤ _
    rw [Finsupp.supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro _ ⟨W, hW, rfl⟩
    have hc : supportCodimension W = 1 := by
      rw [← supportCodimension_openClosureSubscheme j,
        ← supportDegree_zero_iff_supportCodimension_one, supportDegree_openClosureSubscheme]
      exact hW
    obtain ⟨f,hf⟩ := spec_fundamentalCycle_eq_principalDivisor
      (CommRingCat.of (Polynomial ℂ)) W hc
    exact ⟨_, principalDivisor_mem_principalRelations_of_genericDegree_eq _ d f 0 hdeg, hf.symm⟩
  apply Submodule.eq_top_iff'.mpr
  intro c
  obtain ⟨z,hz,hzc⟩ := hle c.property
  exact (show z = c from Subtype.ext hzc) ▸ hz

theorem affine_chow_zero (z : RationalChowGroup (DimensionFunction.comapOpenImmersion δ j) 0) :
    z = 0 := by
  let d := DimensionFunction.comapOpenImmersion δ j
  have hz (w : ChowGroup d 0) : w = 0 := by
    obtain ⟨c,rfl⟩ := classMap_surjective d 0 w
    apply (classMap_eq_zero_iff d 0 c).mpr
    rw [show principalRelations d 0 = ⊤ from affine_principalRelations]
    trivial
  have ht (t : ℚ ⊗[ℤ] ChowGroup d 0) : t = 0 := by
    induction t using TensorProduct.inductionOn with
    | tmul q w => rw [hz w, tmul_zero]
    | add a b ha hb => rw [ha, hb, zero_add]
  apply (chowRationalizationEquiv d 0).symm.injective
  rw [map_zero]
  exact ht _

/-- Chow localization reduces every class to a cycle supported at infinity. -/
theorem exists_infinity_multiple (z : RationalChowGroup δ 0) :
    ∃ a : ℚ, a • rationalInfinityClass = z := by
  let i := (openComplementIdeal j).subschemeι
  have hz : z ∈ LinearMap.ker (rationalChowOpenRestriction δ j 0) :=
    LinearMap.mem_ker.mpr (affine_chow_zero _)
  rw [← range_rationalChowOpenComplementPushforward_eq_ker δ j 0] at hz
  obtain ⟨b,rfl⟩ := hz
  obtain ⟨c,rfl⟩ := rationalClassMap_surjective ((δ).comapClosedImmersion i) 0 b
  rw [rationalChowClosedImmersionPushforward_classMap]
  have hr : closedImmersionPushforward ℚ i c.val ∈
      LinearMap.range (closedImmersionPushforward ℚ i) := ⟨_,rfl⟩
  rw [range_closedImmersionPushforward, Finsupp.mem_supported] at hr
  have hs : closedImmersionPushforward ℚ i c.val ∈ Finsupp.supported ℚ ℚ
      {pointSupport (projectiveLine ℂ) (projectiveLineInfinity ℂ)} := by
    rw [Finsupp.mem_supported]
    intro W hW
    have hx : ambientGenericPoint W ∈ Set.range (openComplementIdeal j).subschemeι.base := hr hW
    rw [range_openComplement, Set.mem_compl_iff, mem_range_projectiveLineXChart_iff_ne_infinity,
      not_not] at hx
    exact Set.mem_singleton_iff.mpr ((pointSupport_ambientGenericPoint W).symm.trans
      (congrArg (pointSupport (projectiveLine ℂ)) hx))
  rw [Finsupp.supported_eq_span_single, Set.image_singleton] at hs
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hs
  refine ⟨a, ?_⟩
  unfold rationalInfinityClass Infinity.rationalClass
  rw [← map_smul]
  exact congrArg (rationalClassMap δ 0) (Subtype.ext ha)

/-- The degree determines the ordinary Chow class, before any Betti quotient. -/
theorem eq_degree_smul_infinity (z : RationalChowGroup δ 0) :
    z = rationalChowDegree ℂ z • rationalInfinityClass := by
  obtain ⟨a,rfl⟩ := exists_infinity_multiple z
  rw [map_smul, rationalChowDegree_infinity, smul_eq_mul, mul_one]

theorem cycleClass_injective : Function.Injective cycleClass := by
  intro z w h
  have hd := congrArg h2Equiv h
  rw [coordinate_cycleClass, coordinate_cycleClass] at hd
  exact (eq_degree_smul_infinity z).trans (by rw [hd, ← eq_degree_smul_infinity])

variable {p q : Point} (hpq : p ≠ q)

/-- The actual rational Chow group, with no further quotient, identifies
with the projected residue image by the original normalized cycle map. -/
def chowResidueEquiv :
    RationalChowGroup δ 0 ≃ₗ[ℚ] LinearMap.range (projection hpq) :=
  LinearEquiv.ofBijective
    (cycleClass.codRestrict (LinearMap.range (projection hpq))
      (fun z ↦ projection_surjective hpq (cycleClass z))) (by
        constructor
        · intro z w h
          exact cycleClass_injective (congrArg Subtype.val h)
        · intro u
          obtain ⟨z,hz⟩ := cycleClass_surjective u.val
          exact ⟨z, Subtype.ext hz⟩)

theorem chowResidueEquiv_apply (z : RationalChowGroup δ 0) :
    (chowResidueEquiv hpq z).val = cycleClass z := rfl

theorem chowResidueEquiv_symm_apply (u : LinearMap.range (projection hpq)) :
    (chowResidueEquiv hpq).symm u = h2Equiv u.val • rationalInfinityClass := by
  apply (chowResidueEquiv hpq).symm_apply_eq.mpr
  apply Subtype.ext
  rw [chowResidueEquiv_apply, map_smul, cycleClass_infinity]
  exact eq_smul_coverGenerator _

/-- Any reduced closed point gives the same inverse on the generator. -/
theorem chowResidueEquiv_symm_generator (x : projectiveLine ℂ)
    (hx : x ≠ genericPoint (projectiveLine ℂ)) :
    (chowResidueEquiv hpq).symm ⟨coverGenerator, projection_surjective hpq coverGenerator⟩ =
      rationalClassMap δ 0 (pointCycle ℂ ℚ x hx) := by
  apply (chowResidueEquiv hpq).symm_apply_eq.mpr
  exact Subtype.ext (cycleClass_pointCycle x hx).symm

/-- Uniqueness concerns the Chow class, allowing many cycle representatives. -/
theorem projection_unique_chow (b : SingularCochains.Cohomology
    (TopCat.of ↥(({p} ∪ {q} : Set Point)ᶜ)) 1) :
    ∃! z, cycleClass z = projection hpq b := by
  obtain ⟨z,hz⟩ := projection_algebraic hpq b
  exact ⟨z,hz,fun _ h ↦ cycleClass_injective (h.trans hz.symm)⟩

end HodgeConjecture.ProjectiveLineProjectedResidue
