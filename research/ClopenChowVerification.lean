module

public import HodgeConjecture.Realization.ClopenCycleClass
public import HodgeConjecture.Realization.DeRham.ProjectiveLineDoubleCoverCoverage
public import HodgeConjecture.Realization.ClopenNaturality
public import HodgeConjecture.Realization.DeRham.ProjectiveLineClopenNaturality
import Lean.Util.CollectAxioms

/-! Focused controls for complementary open subschemes.
Run `make check-clopen-chow` from the repository root. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.ClopenChowVerification

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeConjecture HodgeConjecture.SchemeCycles HodgeConjecture.ClopenChow

universe u

-- No common source, base field, or grading comparison is supplied.
example (U V : Scheme.{u}) [IsNoetherian (U ⨿ V : Scheme.{u})]
    (δ : DimensionFunction (U ⨿ V)) (n : ℤ) :
    letI := openImmersion_isNoetherian (coprod.inl : U ⟶ U ⨿ V)
    letI := openImmersion_isNoetherian (coprod.inr : V ⟶ U ⨿ V)
    ChowGroup δ n ≃ₗ[ℤ] ChowGroup (δ.comapOpenImmersion (coprod.inl : U ⟶ U ⨿ V)) n ×
      ChowGroup (δ.comapOpenImmersion (coprod.inr : V ⟶ U ⨿ V)) n :=
  chowEquiv δ (coprod.inl : U ⟶ U ⨿ V) (coprod.inr : V ⟶ U ⨿ V)
    (isCompl_range_inl_inr U V).symm.compl_eq.symm n

section

variable (Y : Scheme.{u}) [IsNoetherian Y] (δ : DimensionFunction Y) (n : ℤ)

omit [AlgebraicGeometry.IsNoetherian Y] in
private theorem full_empty :
    Set.range (id : Y → Y) = (Set.range (Scheme.emptyTo Y).base)ᶜ := by
  apply Set.ext
  intro y
  constructor
  · rintro _ ⟨x, _⟩
    exact isEmptyElim x
  · exact fun _ ↦ ⟨y, rfl⟩

-- An actual empty residual scheme, including degree zero.
example (z : RationalChowGroup δ n) :
    rationalChowEquiv δ (𝟙 Y) (Scheme.emptyTo Y) (full_empty Y) n z = (z, 0) := by
  apply Prod.ext
  · exact LinearMap.congr_fun (rationalChowOpenRestriction_id Y δ n) z
  · have := openImmersion_isNoetherian (Scheme.emptyTo Y)
    exact (rationalChowGroup_subsingleton (δ.comapOpenImmersion (Scheme.emptyTo Y)) n).elim _ _

-- The integral zero summand can also come first.
example (z : ChowGroup δ n) :
    chowEquiv δ (Scheme.emptyTo Y) (𝟙 Y)
      (complementary_symm (𝟙 Y) (Scheme.emptyTo Y) (full_empty Y)) n z = (0, z) := by
  apply Prod.ext
  · have := openImmersion_isNoetherian (Scheme.emptyTo Y)
    exact (chowGroup_subsingleton (δ.comapOpenImmersion (Scheme.emptyTo Y)) n).elim _ _
  · exact LinearMap.congr_fun (chowOpenRestriction_id Y δ n) z

variable {Y} {U V : Scheme.{u}} (i : U ⟶ Y) (j : V ⟶ Y)
  [IsOpenImmersion i] [IsOpenImmersion j] (h : Set.range i.base = (Set.range j.base)ᶜ)

-- Derive closedness locally and check both orders of orthogonality.
example :
    letI := ClopenChow.isClosedImmersion i j h
    letI := ClopenChow.isClosedImmersion j i (complementary_symm i j h)
    rationalChowProjector δ i n * rationalChowProjector δ j n = 0 ∧
    rationalChowProjector δ j n * rationalChowProjector δ i n = 0 := by
  have := ClopenChow.isClosedImmersion i j h
  have := ClopenChow.isClosedImmersion j i (complementary_symm i j h)
  exact ⟨rationalChowProjector_mul δ i j h n,
    rationalChowProjector_mul δ j i (complementary_symm i j h) n⟩

end

-- Recover the checked equal-sheet comparison, including its structural regradings.
open HodgeConjecture.SplitDoubleCover HodgeConjecture.SplitDoubleCoverChow in
public theorem splitDoubleCover_agrees (k : Type u) [Field k] {X : Scheme.{u}} [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (n : ℤ) :
    (rationalChowEquiv (sourceDimension k p) (inl X) (inr X)
      (isCompl_range_inl_inr X X).symm.compl_eq.symm n).trans
        ((regrade (leftDimension_eq k p) n).prodCongr (regrade (rightDimension_eq k p) n)) =
      SplitDoubleCoverChow.chowEquiv k p n := by
  apply LinearEquiv.ext
  intro z
  rfl

-- General gluing reproduces the existing positive-dimensional P¹ cycle map.
open HodgeConjecture.ProjectiveLineDoubleCoverCoverage
  HodgeConjecture.SplitDoubleCover HodgeConjecture.SplitDoubleCoverChow in
public theorem splitP1_cycleClass_agrees :
    glue (sourceDimension ℂ baseStructure) (inl downstairs) (inr downstairs)
      (isCompl_range_inl_inr downstairs downstairs).symm.compl_eq.symm 0 bettiComparison
      (baseCycleClass.comp (regrade (leftDimension_eq ℂ baseStructure) 0).toLinearMap)
      (baseCycleClass.comp (regrade (rightDimension_eq ℂ baseStructure) 0).toLinearMap) =
    upstairsCycleClass := by
  apply LinearMap.ext
  intro z
  rfl

section Naturality

variable {Y : Scheme.{0}} [IsNoetherian Y] (p : Y ⟶ Spec (.of ℂ))
  (δ : DimensionFunction Y) (n : ℤ) (m : ℕ)
  (L : RationalChowGroup δ n →ₗ[ℚ] SchemeBetti.Cohomology p m)
  (hL : OpenCycleClass.RespectsSupports p δ n m L)

-- The empty open inherits the zero map, including when m = 0.
example (x : Component δ (Scheme.emptyTo Y) n) :
    OpenCycleClass.restrict p δ n m L (Scheme.emptyTo Y) hL x = 0 := by
  have := openImmersion_isNoetherian (Scheme.emptyTo Y)
  have := rationalChowGroup_subsingleton (δ.comapOpenImmersion (Scheme.emptyTo Y)) n
  rw [Subsingleton.elim x 0, map_zero]

-- Reconstruct an ambient map without postulating either component map.
example {U V : Scheme.{0}} (i : U ⟶ Y) (j : V ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
    (h : Set.range i.base = (Set.range j.base)ᶜ) :
    L = ClopenBetti.cycleClass p δ i j h n m (OpenCycleClass.restrict p δ n m L i hL)
      (OpenCycleClass.restrict p δ n m L j hL) :=
  ClopenBetti.eq_cycleClass_restrict p δ i j h n m L hL

end Naturality

namespace Swapped

open ProjectiveLineDoubleCoverCoverage

/-- Interchange both Betti outputs while leaving the actual Chow map unchanged. -/
public def swapped : CoverChow →ₗ[ℚ] CoverBetti :=
  bettiComparison.symm.toLinearMap.comp
    ((LinearEquiv.prodComm ℚ _ _).toLinearMap.comp
      (bettiComparison.toLinearMap.comp upstairsCycleClass))

/-- A linear map alone cannot descend, even to the first summand of the
split double cover. The infinity point on the second copy detects failure. -/
public theorem no_left_restriction :
    ¬ ∃ a : BaseChow →ₗ[ℚ] SplitDoubleCoverBetti.BaseBetti baseStructure 2,
      ∀ z, SchemeBetti.pullback (SplitDoubleCover.inl downstairs)
        (SplitDoubleCover.inl_sourceStructure baseStructure) 2 (swapped z) =
          a (SplitDoubleCoverChow.leftRestriction ℂ baseStructure 0 z) := by
  rintro ⟨a, ha⟩
  have h := ha (SplitDoubleCoverChow.rightPush ℂ baseStructure 0
    ProjectiveLineBettiCycleClass.rationalInfinityClass)
  rw [← SplitDoubleCoverBetti.cohomologyEquiv_fst,
    SplitDoubleCoverChow.leftRestriction_rightPush, map_zero] at h
  change (bettiComparison (bettiComparison.symm
    ((bettiComparison (upstairsCycleClass (SplitDoubleCoverChow.rightPush ℂ baseStructure 0
      ProjectiveLineBettiCycleClass.rationalInfinityClass))).swap))).1 = 0 at h
  rw [bettiComparison.apply_symm_apply, upstairsCycleClass_components,
    SplitDoubleCoverChow.chowEquiv_rightPush] at h
  change baseComparison (model.cycleClass ProjectiveLineBettiCycleClass.rationalInfinityClass) = 0 at h
  rw [ProjectiveLineHodgeCycleClass.model_cycleClass,
    ProjectiveLineBettiCycleClass.cycleClass_infinity] at h
  exact ProjectiveLineBettiCohomology.coverGenerator_ne_zero
    (baseComparison.injective (h.trans (map_zero baseComparison).symm))

end Swapped

end HodgeConjecture.ClopenChowVerification

end

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  let declarations := [
    `HodgeConjecture.ClopenChow.complementary_symm,
    `HodgeConjecture.ClopenChow.isClosedImmersion,
    `HodgeConjecture.ClopenChow.restriction_push_self,
    `HodgeConjecture.ClopenChow.splitOfExact,
    `HodgeConjecture.ClopenChow.chowPush,
    `HodgeConjecture.ClopenChow.rationalChowPush,
    `HodgeConjecture.ClopenChow.chowRestriction_push_self,
    `HodgeConjecture.ClopenChow.rationalChowRestriction_push_self,
    `HodgeConjecture.ClopenChow.chowEquiv,
    `HodgeConjecture.ClopenChow.rationalChowEquiv,
    `HodgeConjecture.ClopenChow.chowEquiv_apply,
    `HodgeConjecture.ClopenChow.rationalChowEquiv_apply,
    `HodgeConjecture.ClopenChow.rationallyEquivalent_iff,
    `HodgeConjecture.ClopenChow.mem_rationalPrincipalRelations_iff,
    `HodgeConjecture.ClopenChow.rationalChowEquiv_rationalize,
    `HodgeConjecture.ClopenChow.chowEquiv_symm_apply,
    `HodgeConjecture.ClopenChow.rationalChowEquiv_symm_apply,
    `HodgeConjecture.ClopenChow.chowRestriction_push_cross,
    `HodgeConjecture.ClopenChow.rationalChowRestriction_push_cross,
    `HodgeConjecture.ClopenChow.chowProjector,
    `HodgeConjecture.ClopenChow.rationalChowProjector,
    `HodgeConjecture.ClopenChow.chowProjector_idempotent,
    `HodgeConjecture.ClopenChow.rationalChowProjector_idempotent,
    `HodgeConjecture.ClopenChow.chowProjector_add,
    `HodgeConjecture.ClopenChow.rationalChowProjector_add,
    `HodgeConjecture.ClopenChow.chowProjector_mul,
    `HodgeConjecture.ClopenChow.rationalChowProjector_mul,
    `HodgeConjecture.ClopenChow.chowGroup_subsingleton,
    `HodgeConjecture.ClopenChow.rationalChowGroup_subsingleton,
    `HodgeConjecture.ClopenChow.Component,
    `HodgeConjecture.ClopenChow.map_reconstruct,
    `HodgeConjecture.ClopenChow.glue,
    `HodgeConjecture.ClopenChow.glue_restrict,
    `HodgeConjecture.ClopenChow.glue_unique,
    `HodgeConjecture.ClopenChow.glue_push_left,
    `HodgeConjecture.ClopenChow.glue_push_right,
    `HodgeConjecture.ClopenChow.glue_projectors,
    `HodgeConjecture.ClopenBetti.isZero_of_isEmpty,
    `HodgeConjecture.ClopenBetti.restriction_isIso,
    `HodgeConjecture.ClopenBetti.pullback_prod_bijective,
    `HodgeConjecture.ClopenBetti.range_complexPoints,
    `HodgeConjecture.ClopenBetti.cohomologyEquiv,
    `HodgeConjecture.ClopenBetti.cohomologyEquiv_fst,
    `HodgeConjecture.ClopenBetti.cohomologyEquiv_snd,
    `HodgeConjecture.ClopenBetti.cycleClass,
    `HodgeConjecture.ClopenBetti.cycleClass_restrict,
    `HodgeConjecture.ClopenBetti.cycleClass_unique,
    `HodgeConjecture.ClopenBetti.cycleClass_push,
    `HodgeConjecture.ClopenChowVerification.splitDoubleCover_agrees,
    `HodgeConjecture.ClopenChowVerification.splitP1_cycleClass_agrees,
    `HodgeConjecture.SingularSupports.exists_forget_iff_pullback_eq_zero,
    `HodgeConjecture.OpenCycleClass.fundamentalClass,
    `HodgeConjecture.OpenCycleClass.ext,
    `HodgeConjecture.OpenCycleClass.restrict_closure,
    `HodgeConjecture.OpenCycleClass.complexSupport,
    `HodgeConjecture.OpenCycleClass.RespectsSupports,
    `HodgeConjecture.OpenCycleClass.pullback_eq_zero,
    `HodgeConjecture.OpenCycleClass.ker_le,
    `HodgeConjecture.OpenCycleClass.restrict,
    `HodgeConjecture.OpenCycleClass.restrict_apply,
    `HodgeConjecture.OpenCycleClass.restrict_unique,
    `HodgeConjecture.OpenCycleClass.restrict_fundamentalClass,
    `HodgeConjecture.OpenCycleClass.natural_iff_fundamentalClass,
    `HodgeConjecture.OpenCycleClass.restrict_respectsSupports,
    `HodgeConjecture.OpenCycleClass.restrict_comp,
    `HodgeConjecture.OpenCycleClass.respectsSupports_iff,
    `HodgeConjecture.ClopenBetti.natural_iff_complement_supported,
    `HodgeConjecture.ClopenBetti.eq_cycleClass_iff,
    `HodgeConjecture.ClopenBetti.eq_cycleClass_restrict,
    `HodgeConjecture.ClopenBetti.restrict_eq_pullback_push,
    `HodgeConjecture.SchemeBetti.structureEquiv,
    `HodgeConjecture.SchemeBetti.structureEquiv_pullback,
    `HodgeConjecture.SplitDoubleCoverBetti.clopen_cohomologyEquiv,
    `HodgeConjecture.ProjectiveLineDoubleCoverCoverage.upstairsCycleClass_inl,
    `HodgeConjecture.ProjectiveLineDoubleCoverCoverage.upstairsCycleClass_inr,
    `HodgeConjecture.ProjectiveLineDoubleCoverCoverage.leftCycleClass,
    `HodgeConjecture.ProjectiveLineDoubleCoverCoverage.rightCycleClass,
    `HodgeConjecture.ProjectiveLineDoubleCoverCoverage.upstairsCycleClass_eq_clopen,
    `HodgeConjecture.ProjectiveLineDoubleCoverCoverage.upstairsCycleClass_push,
    `HodgeConjecture.ClopenChowVerification.Swapped.swapped,
    `HodgeConjecture.ClopenChowVerification.Swapped.no_left_restriction]
  for declaration in declarations do
    unless (env.find? declaration).isSome do
      throwError "Missing declaration {declaration}"
    let axioms ← Lean.collectAxioms declaration
    let actual := axioms.toList
    for axiomName in actual do
      unless permitted.contains axiomName do
        throwError "Unexpected axiom {axiomName} in {declaration}"
    logInfo m!"PASS standard-three axiom allowlist: {declaration}; actual {actual}"
