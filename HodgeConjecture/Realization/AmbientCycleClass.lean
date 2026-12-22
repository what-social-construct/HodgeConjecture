module

public import HodgeConjecture.Realization.OpenCycleClass

@[expose] public section

/-!
# Constructing a Betti realization on the ordinary rational Chow quotient

The input is a class for each integral support in the chosen degree.
The relation test involves precisely the actual principal divisors on
degree-one-higher carriers. No map on Chow groups is part of the input.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.AmbientCycleClass

open AlgebraicGeometry CategoryTheory SchemeCycles OpenCycleClass

variable {Y : Scheme.{0}} (p : Y ⟶ Spec (.of ℂ)) (δ : DimensionFunction Y) (n : ℤ) (m : ℕ)

theorem isClosed_complexSupport (W : IntegralClosedSubscheme Y) :
    IsClosed (complexSupport p W) := by
  let O : Y.Opens := ⟨(W.val.support : Set Y)ᶜ, W.val.support.isClosed.isOpen_compl⟩
  have he : (complexSupport p W)ᶜ = {x : Scheme.ComplexPoints p | x.Mem O} := by
    ext x
    constructor
    · intro hx
      obtain ⟨t⟩ : Nonempty (Spec (.of ℂ)) := inferInstance
      exact (Scheme.ComplexPoints.mem_iff t).mpr (fun ht ↦ hx ⟨t, ht⟩)
    · rintro hx ⟨t, ht⟩
      exact ((Scheme.ComplexPoints.mem_iff t).mp hx : x.hom.base t ∉ W.val.support) ht
  rw [← isOpen_compl_iff, he]
  exact Scheme.ComplexPoints.isOpen_setOf_mem O

/-- The coefficient of a homogeneous cycle at each allowed support. -/
def coefficients : cyclesOfDegree ℚ δ n ≃ₗ[ℚ]
    ({W : IntegralClosedSubscheme Y // supportDegree δ W = n} →₀ ℚ) :=
  Finsupp.supportedEquivFinsupp {W | supportDegree δ W = n}

theorem coefficients_apply (c : cyclesOfDegree ℚ δ n)
    (W : {W : IntegralClosedSubscheme Y // supportDegree δ W = n}) :
    coefficients δ n c W = c.val W.val := rfl

variable (a : ∀ W : IntegralClosedSubscheme Y, supportDegree δ W = n → SchemeBetti.Cohomology p m)

/-- The linear combination with the coefficients of the given cycle. -/
def onCycles : cyclesOfDegree ℚ δ n →ₗ[ℚ] SchemeBetti.Cohomology p m :=
  (Finsupp.linearCombination ℚ (fun W : {W // supportDegree δ W = n} ↦ a W.val W.property)).comp
    (coefficients δ n).toLinearMap

theorem onCycles_fundamentalCycle (W : IntegralClosedSubscheme Y) (hW : supportDegree δ W = n) :
    onCycles p δ n m a
      ⟨fundamentalCycle ℚ W, fundamentalCycle_mem_cyclesOfDegree ℚ δ n W hW⟩ = a W hW := by
  have h : coefficients δ n
      ⟨fundamentalCycle ℚ W, fundamentalCycle_mem_cyclesOfDegree ℚ δ n W hW⟩ =
        Finsupp.single ⟨W, hW⟩ 1 := by
    apply (coefficients δ n).eq_symm_apply.mp
    exact Subtype.ext (Finsupp.supportedEquivFinsupp_symm_single
      {Z | supportDegree δ Z = n} ⟨W, hW⟩ (1 : ℚ)).symm
  rw [onCycles, LinearMap.comp_apply, LinearEquiv.coe_coe, h,
    Finsupp.linearCombination_single, one_smul]

variable [IsNoetherian Y]

/-- Test only the principal divisors used in the existing definition of Chow. -/
def KillsPrincipal : Prop :=
  ∀ d : PrincipalRelationData δ n,
    onCycles p δ n m a (cyclesOfDegreeRationalize δ n (principalRelation δ n d)) = 0

def ofGenerators (h : KillsPrincipal p δ n m a) :
    RationalChowGroup δ n →ₗ[ℚ] SchemeBetti.Cohomology p m :=
  (rationalPrincipalRelations δ n).liftQ (onCycles p δ n m a) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨d, rfl⟩
    exact h d)

theorem ofGenerators_apply (h : KillsPrincipal p δ n m a) (c : cyclesOfDegree ℚ δ n) :
    ofGenerators p δ n m a h (rationalClassMap δ n c) = onCycles p δ n m a c := rfl

theorem ofGenerators_fundamentalClass (h : KillsPrincipal p δ n m a)
    (W : IntegralClosedSubscheme Y) (hW : supportDegree δ W = n) :
    ofGenerators p δ n m a h (fundamentalClass δ n W hW) = a W hW :=
  onCycles_fundamentalCycle p δ n m a W hW

theorem onCycles_eq_comp (L : RationalChowGroup δ n →ₗ[ℚ] SchemeBetti.Cohomology p m)
    (hL : ∀ W hW, L (fundamentalClass δ n W hW) = a W hW) :
    onCycles p δ n m a = L.comp (rationalClassMap δ n) := by
  let e := (coefficients δ n).symm
  have he : (onCycles p δ n m a).comp e.toLinearMap =
      (L.comp (rationalClassMap δ n)).comp e.toLinearMap := by
    apply Finsupp.lhom_ext'
    intro W
    apply LinearMap.ext_ring
    have hw : e (Finsupp.single W 1) =
        ⟨fundamentalCycle ℚ W.val, fundamentalCycle_mem_cyclesOfDegree ℚ δ n W.val W.property⟩ :=
      Subtype.ext (Finsupp.supportedEquivFinsupp_symm_single {Z | supportDegree δ Z = n} W 1)
    change onCycles p δ n m a (e (Finsupp.single W 1)) =
      L (rationalClassMap δ n (e (Finsupp.single W 1)))
    rw [hw, onCycles_fundamentalCycle p δ n m a W.val W.property]
    exact (hL _ _).symm
  exact LinearMap.ext fun c ↦ by
    obtain ⟨v, rfl⟩ := e.surjective c
    exact LinearMap.congr_fun he v

theorem killsPrincipal_iff :
    KillsPrincipal p δ n m a ↔
      ∃! L : RationalChowGroup δ n →ₗ[ℚ] SchemeBetti.Cohomology p m,
        ∀ W hW, L (fundamentalClass δ n W hW) = a W hW := by
  constructor
  · intro h
    refine ⟨ofGenerators p δ n m a h, ofGenerators_fundamentalClass p δ n m a h, ?_⟩
    intro L hL
    exact OpenCycleClass.ext δ n fun W hW ↦
      (hL W hW).trans (ofGenerators_fundamentalClass p δ n m a h W hW).symm
  · rintro ⟨L, hL, _⟩ d
    rw [onCycles_eq_comp p δ n m a L hL, LinearMap.comp_apply,
      rationalClassMap_principalRelation, map_zero]

/-- It suffices to exhibit separate relative representatives, even when
the supported groups have noninjective forgetful maps. -/
theorem ofGenerators_respectsSupports (h : KillsPrincipal p δ n m a)
    (ha : ∀ W hW, ∃ τ : SingularSupports.Supported _ (complexSupport p W) m,
      SingularSupports.forget _ (complexSupport p W) m τ = a W hW) :
    RespectsSupports p δ n m (ofGenerators p δ n m a h) := by
  intro W hW
  rw [ofGenerators_fundamentalClass]
  exact ha W hW

end HodgeConjecture.AmbientCycleClass

end
