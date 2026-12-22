module

public import HodgeConjecture.Realization.ClopenSupported
public import HodgeConjecture.Realization.DeRham.ProjectiveLineSupported
public import HodgeConjecture.Realization.DeRham.ProjectiveLineDoubleCoverCoverage

@[expose] public section

/-!
# Clopen naturality for the split double cover of the projective line

The Mayer–Vietoris splitting and the singular cochain splitting agree on
every split double cover. On the double cover of P¹, both original Betti
pullbacks of the upstairs cycle class agree with the classes of the open
Chow restrictions. Thus the original map is the native clopen gluing of
the two P¹ maps, and closed pushforward realizes extension by zero.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory

namespace SchemeBetti

variable {X Y : Scheme.{0}} {p q : X ⟶ Spec (.of ℂ)} {r : Y ⟶ Spec (.of ℂ)}

/-- Transport native Betti cohomology along an equality of structure maps. -/
def structureEquiv (h : p = q) (m : ℕ) : Cohomology p m ≃ₗ[ℚ] Cohomology q m :=
  LinearEquiv.cast (R := ℚ) (M := fun s : X ⟶ Spec (.of ℂ) ↦ ↥(Cohomology s m)) h

theorem structureEquiv_pullback (i : X ⟶ Y) (h : i ≫ r = p) (m : ℕ) (z : Cohomology r m) :
    structureEquiv h m (pullback (y := r) i rfl m z) = pullback i h m z := by
  cases h
  rfl

end SchemeBetti

open SplitDoubleCover

/-- On any complex split double cover the two native splittings agree in
every degree, after identifying the structure maps of the summands. -/
theorem SplitDoubleCoverBetti.clopen_cohomologyEquiv {X : Scheme.{0}}
    (p : X ⟶ Spec (.of ℂ)) (m : ℕ) :
    (ClopenBetti.cohomologyEquiv (sourceStructure p) (inl X) (inr X)
      (isCompl_range_inl_inr X X).symm.compl_eq.symm m).trans
        ((SchemeBetti.structureEquiv (inl_sourceStructure p) m).prodCongr
          (SchemeBetti.structureEquiv (inr_sourceStructure p) m)) =
      SplitDoubleCoverBetti.cohomologyEquiv p m := by
  apply LinearEquiv.ext
  intro z
  apply Prod.ext
  · exact (SchemeBetti.structureEquiv_pullback (inl X) (inl_sourceStructure p) m z).trans
      (SplitDoubleCoverBetti.cohomologyEquiv_fst p m z).symm
  · exact (SchemeBetti.structureEquiv_pullback (inr X) (inr_sourceStructure p) m z).trans
      (SplitDoubleCoverBetti.cohomologyEquiv_snd p m z).symm

namespace ProjectiveLineDoubleCoverCoverage

open SchemeCycles SplitDoubleCoverChow

/-- Restricting the original class along the first inclusion. -/
theorem upstairsCycleClass_inl (z : CoverChow) :
    SchemeBetti.pullback (inl downstairs) (inl_sourceStructure baseStructure) 2
      (upstairsCycleClass z) =
    baseCycleClass (regrade (leftDimension_eq ℂ baseStructure) 0
      (rationalChowOpenRestriction (sourceDimension ℂ baseStructure) (inl downstairs) 0 z)) :=
  (SplitDoubleCoverBetti.cohomologyEquiv_fst baseStructure 2 (upstairsCycleClass z)).symm.trans
    (congrArg Prod.fst (upstairsCycleClass_components z))

/-- Restricting the original class along the second inclusion. -/
theorem upstairsCycleClass_inr (z : CoverChow) :
    SchemeBetti.pullback (inr downstairs) (inr_sourceStructure baseStructure) 2
      (upstairsCycleClass z) =
    baseCycleClass (regrade (rightDimension_eq ℂ baseStructure) 0
      (rationalChowOpenRestriction (sourceDimension ℂ baseStructure) (inr downstairs) 0 z)) :=
  (SplitDoubleCoverBetti.cohomologyEquiv_snd baseStructure 2 (upstairsCycleClass z)).symm.trans
    (congrArg Prod.snd (upstairsCycleClass_components z))

/-- The existing P¹ class on the first summand, in the inherited grading. -/
def leftCycleClass :
    ClopenChow.Component (sourceDimension ℂ baseStructure) (inl downstairs) 0 →ₗ[ℚ]
      SchemeBetti.Cohomology (inl downstairs ≫ sourceStructure) 2 :=
  (SchemeBetti.structureEquiv (inl_sourceStructure baseStructure) 2).symm.toLinearMap.comp
    (baseCycleClass.comp (regrade (leftDimension_eq ℂ baseStructure) 0).toLinearMap)

/-- The existing P¹ class on the second summand, in the inherited grading. -/
def rightCycleClass :
    ClopenChow.Component (sourceDimension ℂ baseStructure) (inr downstairs) 0 →ₗ[ℚ]
      SchemeBetti.Cohomology (inr downstairs ≫ sourceStructure) 2 :=
  (SchemeBetti.structureEquiv (inr_sourceStructure baseStructure) 2).symm.toLinearMap.comp
    (baseCycleClass.comp (regrade (rightDimension_eq ℂ baseStructure) 0).toLinearMap)

/-- The actual projective-line double-cover map is the native clopen gluing. -/
theorem upstairsCycleClass_eq_clopen :
    upstairsCycleClass = ClopenBetti.cycleClass sourceStructure
      (sourceDimension ℂ baseStructure) (inl downstairs) (inr downstairs)
      (isCompl_range_inl_inr downstairs downstairs).symm.compl_eq.symm 0 2
      leftCycleClass rightCycleClass := by
  apply ClopenBetti.cycleClass_unique
  · intro z
    apply (SchemeBetti.structureEquiv (inl_sourceStructure baseStructure) 2).eq_symm_apply.mpr
    exact (SchemeBetti.structureEquiv_pullback (inl downstairs)
      (inl_sourceStructure baseStructure) 2 (upstairsCycleClass z)).trans (upstairsCycleClass_inl z)
  · intro z
    apply (SchemeBetti.structureEquiv (inr_sourceStructure baseStructure) 2).eq_symm_apply.mpr
    exact (SchemeBetti.structureEquiv_pullback (inr downstairs)
      (inr_sourceStructure baseStructure) 2 (upstairsCycleClass z)).trans (upstairsCycleClass_inr z)

/-- Both closed inclusions realize extension by zero in the original P¹ coordinates. -/
theorem upstairsCycleClass_push (x y : BaseChow) :
    upstairsCycleClass (leftPush ℂ baseStructure 0 x) =
      bettiComparison.symm (baseCycleClass x, 0) ∧
    upstairsCycleClass (rightPush ℂ baseStructure 0 y) =
      bettiComparison.symm (0, baseCycleClass y) := by
  constructor
  · apply bettiComparison.injective
    rw [upstairsCycleClass_components, bettiComparison.apply_symm_apply]
    simp only [chowComparison, chowEquiv_leftPush, map_zero]
  · apply bettiComparison.injective
    rw [upstairsCycleClass_components, bettiComparison.apply_symm_apply]
    simp only [chowComparison, chowEquiv_rightPush, map_zero]

private theorem respectsSupports_regrade {X : Scheme.{0}} [IsNoetherian X]
    {p q : X ⟶ Spec (.of ℂ)} {δ ε : DimensionFunction X}
    (hp : p = q) (hd : δ = ε) (n : ℤ) (m : ℕ)
    (L : RationalChowGroup ε n →ₗ[ℚ] SchemeBetti.Cohomology q m)
    (hL : OpenCycleClass.RespectsSupports q ε n m L) :
    OpenCycleClass.RespectsSupports p δ n m
      ((SchemeBetti.structureEquiv hp m).symm.toLinearMap.comp
        (L.comp (regrade hd n).toLinearMap)) := by
  cases hp
  cases hd
  exact hL

/-- The original upstairs realization now restricts to every open,
including opens meeting both copies in proper open subsets. -/
theorem upstairsCycleClass_respectsSupports :
    OpenCycleClass.RespectsSupports sourceStructure (sourceDimension ℂ baseStructure)
      0 2 upstairsCycleClass := by
  rw [upstairsCycleClass_eq_clopen]
  apply ClopenBetti.cycleClass_respectsSupports
  · exact respectsSupports_regrade (inl_sourceStructure baseStructure)
      (leftDimension_eq ℂ baseStructure) 0 2 baseCycleClass
      ProjectiveLineProductBetti.canonicalCycleClass_respectsSupports
  · exact respectsSupports_regrade (inr_sourceStructure baseStructure)
      (rightDimension_eq ℂ baseStructure) 0 2 baseCycleClass
      ProjectiveLineProductBetti.canonicalCycleClass_respectsSupports

end ProjectiveLineDoubleCoverCoverage

end HodgeConjecture

end
