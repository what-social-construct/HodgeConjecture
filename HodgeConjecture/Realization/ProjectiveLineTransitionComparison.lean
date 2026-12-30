module

public import HodgeConjecture.Realization.ProjectiveLineTransition
public import HodgeConjecture.Realization.ProjectiveLineTransitionDegree
public import HodgeConjecture.Realization.DeRham.ProjectiveLineSchemeCycleClass
public import HodgeConjecture.Realization.Etale.KummerSign

/-!
# Comparing the two integral Chern images on the complex projective line

The common source is the group of transitions on the ordered cover.
The scheme de Rham realization and the integral étale Kummer realization
are injective on that source. Thus the images are additively equivalent,
with the same representative in both directions.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ProjectiveLineTransition

open AlgebraicGeometry CategoryTheory EtaleLine EtaleRuling EtaleTate
open ProjectiveLineDeRham SchemeCycles ProjectiveLineCycles

theorem clutchEquiv_generator : clutchEquiv generator = hyperplane := by
  have ht : LaurentDeRham.variableUnit ℂ = (LaurentPolynomial.isUnit_T (R := ℂ) 1).unit :=
    Units.ext rfl
  rw [generator, clutchEquiv_transitionClass, ht]
  rfl

/-- The existing Čech Chern map followed by the scheme de Rham comparison. -/
def schemeChern : TransitionPicard ℂ →+ SchemeH2 ℂ :=
  (schemeComparisonIso ℂ).toLinearEquiv.toAddEquiv.toAddMonoidHom.comp
    (ProjectiveLineDeRham.firstChern ℂ)

theorem schemeChern_generator : schemeChern generator = schemeChernCoordinate ℂ := rfl

theorem schemeChern_injective : Function.Injective schemeChern :=
  (schemeComparisonIso ℂ).toLinearEquiv.injective.comp deRham_injective

theorem schemeChern_residue (x : TransitionPicard ℂ) :
    schemeResidueEquiv ℂ (schemeChern x) = (powers.symm x : ℂ) := by
  obtain ⟨j, rfl⟩ := powers.surjective x
  rw [AddEquiv.symm_apply_apply]
  exact (schemeResidueEquiv_comparison ℂ _).trans (residue_powers j)

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Take the Kummer boundary of the clutched transition, at every level. -/
def etaleChern : TransitionPicard ℂ →+ integral ℓ 2 line :=
  (EtaleTate.firstChern pL ℓ).comp clutchEquiv.toAddMonoidHom

theorem etaleChern_transitionClass (u : Additive (LaurentPolynomial ℂ)ˣ) (n : ℕ) :
    (etaleChern ℓ (transitionClass ℂ u)).val n =
      clutchAt ℓ n (kummerUnits pG ℓ n ((affineUnits (.of (LaurentPolynomial ℂ))).symm u)) :=
  kummer_clutch ℓ n _

theorem etaleChern_generator : etaleChern ℓ generator = integralHyperplane ℓ := by
  rw [etaleChern, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, clutchEquiv_generator]
  rfl

theorem etaleChern_powers (j : ℤ) : etaleChern ℓ (powers j) = j • integralHyperplane ℓ := by
  rw [powers_apply, map_zsmul, etaleChern_generator]

/-- At a single level the exponent is visible modulo ℓ^n. -/
theorem etaleChern_stage (j : ℤ) (n : ℕ) :
    (etaleChern ℓ (powers j)).val n =
      EtaleAdic.Tower.multiples (integralHyperplane ℓ) n (j : ZMod (ℓ ^ n)) := by
  let := EtaleAdic.Tower.residueModule (tower ℓ 2 line) n
  rw [etaleChern_powers]
  change j • (integralHyperplane ℓ).val n =
    (j : ZMod (ℓ ^ n)) • (integralHyperplane ℓ).val n
  rw [Int.cast_smul_eq_zsmul]

theorem etaleChern_stage_zero_iff (x : TransitionPicard ℂ) (n : ℕ) :
    (etaleChern ℓ x).val n = 0 ↔ (ℓ : ℤ) ^ n ∣ powers.symm x := by
  obtain ⟨j, rfl⟩ := powers.surjective x
  rw [AddEquiv.symm_apply_apply, etaleChern_stage,
    ← map_zero (EtaleAdic.Tower.multiples (integralHyperplane ℓ) n),
    (EtaleAdic.Tower.multiples_injective (integralHyperplane ℓ) (hyperplane_order ℓ) n).eq_iff]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd j (ℓ ^ n)).trans (by rw [Nat.cast_pow])

theorem etaleChern_injective : Function.Injective (etaleChern ℓ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨j, rfl⟩ := powers.surjective x
  rw [etaleChern_powers, ← Int.cast_smul_eq_zsmul ℤ_[ℓ]] at hx
  have he := EtaleAdic.Tower.smul_eq_zero_of_order (integralHyperplane ℓ) (hyperplane_order ℓ) hx
  rw [Int.cast_eq_zero] at he
  rw [he, map_zero]

/-- The additive equivalence on the actual Chern images. -/
def chernEquiv : schemeChern.range ≃+ (etaleChern ℓ).range :=
  (AddMonoidHom.ofInjective schemeChern_injective).symm.trans
    (AddMonoidHom.ofInjective (etaleChern_injective ℓ))

theorem chernEquiv_apply (x : TransitionPicard ℂ) :
    (chernEquiv ℓ ⟨schemeChern x, x, rfl⟩).val = etaleChern ℓ x := by
  change etaleChern ℓ ((AddMonoidHom.ofInjective schemeChern_injective).symm
    (AddMonoidHom.ofInjective schemeChern_injective x)) = _
  rw [AddEquiv.symm_apply_apply]

/-- The actual overlap class of d log T corresponds to the positive Kummer class. -/
theorem chernEquiv_dlogT :
    (chernEquiv ℓ ⟨schemeOverlapClass ℂ (LaurentDeRham.dlogT ℂ), generator,
      schemeChern_generator.trans (schemeOverlapClass_dlogT ℂ).symm⟩).val =
      integralHyperplane ℓ := by
  have he : (⟨schemeOverlapClass ℂ (LaurentDeRham.dlogT ℂ), generator,
      schemeChern_generator.trans (schemeOverlapClass_dlogT ℂ).symm⟩ : schemeChern.range) =
      ⟨schemeChern generator, generator, rfl⟩ :=
    Subtype.ext ((schemeOverlapClass_dlogT ℂ).trans schemeChern_generator.symm)
  rw [he, chernEquiv_apply, etaleChern_generator]

/-- The degree map on the ordinary Chow quotient selects a common transition. -/
def chowTransition : ChowGroup (dimensionFunction ℂ) 0 →+ TransitionPicard ℂ :=
  powers.toAddMonoidHom.comp (integralChowDegree ℂ).toAddMonoidHom

theorem chowTransition_infinity :
    chowTransition (ProjectiveLineCycleClass.integralInfinityClass ℂ) = generator := by
  change powers (integralChowDegree ℂ (ProjectiveLineCycleClass.integralInfinityClass ℂ)) = _
  rw [ProjectiveLineCycleClass.integralChowDegree_infinity, powers_apply, one_zsmul]

theorem chowTransition_surjective : Function.Surjective chowTransition := by
  intro x
  obtain ⟨j, rfl⟩ := powers.surjective x
  refine ⟨j • ProjectiveLineCycleClass.integralInfinityClass ℂ, ?_⟩
  rw [map_zsmul, chowTransition_infinity, powers_apply]

theorem schemeChern_chow (z : ChowGroup (dimensionFunction ℂ) 0) :
    schemeChern (chowTransition z) = ProjectiveLineSchemeCycleClass.integralCycleClass ℂ z := by
  change (schemeComparisonIso ℂ).hom (ProjectiveLineDeRham.firstChern ℂ
    (powers (integralChowDegree ℂ z))) = _
  rw [powers_apply, map_zsmul]
  rfl

theorem etaleChern_chow (z : ChowGroup (dimensionFunction ℂ) 0) :
    etaleChern ℓ (chowTransition z) = integralChowDegree ℂ z • integralHyperplane ℓ :=
  etaleChern_powers ℓ _

theorem chernEquiv_chow (z : ChowGroup (dimensionFunction ℂ) 0) :
    (chernEquiv ℓ ⟨ProjectiveLineSchemeCycleClass.integralCycleClass ℂ z,
      chowTransition z, schemeChern_chow z⟩).val =
      integralChowDegree ℂ z • integralHyperplane ℓ := by
  have he : (⟨ProjectiveLineSchemeCycleClass.integralCycleClass ℂ z,
      chowTransition z, schemeChern_chow z⟩ : schemeChern.range) =
      ⟨schemeChern (chowTransition z), chowTransition z, rfl⟩ :=
    Subtype.ext (schemeChern_chow z).symm
  rw [he, chernEquiv_apply, etaleChern_chow]

/-- Pulling the common class of infinity back along the two rulings
in the prescribed order gives the integral signed cycle. -/
theorem infinity_signed :
    let u := etaleChern ℓ (chowTransition (ProjectiveLineCycleClass.integralInfinityClass ℂ))
    integralPull ℓ 2 (projectiveLineProductSnd ℂ) u -
      integralPull ℓ 2 (projectiveLineProductFst ℂ) u = integralCycle ℓ := by
  rw [chowTransition_infinity, etaleChern_generator]
  rfl

end HodgeConjecture.ProjectiveLineTransition
