module

public import HodgeConjecture.Realization.IrreducibleChow
public import HodgeConjecture.Realization.ToricClosedSupport
public import HodgeConjecture.Realization.ToricSupportProjector
import HodgeConjecture.Realization.TopDimensionalCycleClass
import Mathlib.Tactic.Module

/-!
# Ordinary Chow representatives on one closed toric support

Use the actual closed immersion and the ambient map constructed from
supported orientations. A local span condition detects existence.
In generic degree on an irreducible complex support a single nonzero
reading proves injectivity, independently of the span condition.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ToricSupportedComparison

open AlgebraicGeometry CategoryTheory DiagonalToric SchemeCycles AmbientCycleClass

attribute [local instance] toric_noetherian

variable {I : Type} [DecidableEq I] [Fintype I]
  (δ : DimensionFunction (variety ℂ I)) (n : ℤ) (k : ℕ)
  (τ : Representatives (toricBase I) δ n (k + 1))
  (h : HasResidues (toricBase I) δ n k τ)
  {F : Set (variety ℚ I)} (hF : IsClosed F)

local notation "i" => Scheme.IdealSheafData.subschemeι (supportIdeal hF)
local notation "δF" => DimensionFunction.comapClosedImmersion δ i

/-- Push forward the original Chow class on the reduced closed scheme,
then realize it in the absolute cohomology of the complex model. -/
def closedRealization : RationalChowGroup δF n →ₗ[ℚ] Betti I (k + 1) :=
  (ofResidues (toricBase I) δ n k τ h).comp
    (rationalChowClosedImmersionPushforward δF δ i
      (fun W ↦ (supportDegree_comapClosedImmersion δ i W).symm) n)

local notation "L" => closedRealization δ n k τ h hF

/-- The kernel can be tested before taking the Chow quotient, using
the boundary from the complement of this support alone. -/
theorem closedRealization_zero_iff (c : cyclesOfDegree ℚ δF n) :
    L (rationalClassMap δF n c) = 0 ↔
      Finsupp.linearCombination ℚ (closedOrientation (toricBase I) δ n k τ i)
        (coefficients δF n c) ∈ LinearMap.range (SingularSupports.residue _
          (pointsOver (toricBase I) (Set.range (supportIdeal hF).subschemeι.base)) k) := by
  rw [LinearMap.mem_range, SingularSupports.exists_residue_iff,
    ← closed_cycle_formula (toricBase I) δ n k τ i h c]
  rfl

/-- Exact injectivity criterion in any degree and on any closed support. -/
theorem closedRealization_injective_iff :
    Function.Injective L ↔ ∀ c : cyclesOfDegree ℚ δF n,
      Finsupp.linearCombination ℚ (closedOrientation (toricBase I) δ n k τ i)
        (coefficients δF n c) ∈ LinearMap.range (SingularSupports.residue _
          (pointsOver (toricBase I) (Set.range (supportIdeal hF).subschemeι.base)) k) →
      c ∈ rationalPrincipalRelations δF n := by
  constructor
  · intro hi c hc
    apply (rationalClassMap_eq_zero_iff δF n c).mp
    exact hi (((closedRealization_zero_iff δ n k τ h hF c).mpr hc).trans (map_zero L).symm)
  · intro hr x y hxy
    obtain ⟨c, hc⟩ := rationalClassMap_surjective δF n (x - y)
    apply sub_eq_zero.mp
    rw [← hc, rationalClassMap_eq_zero_iff]
    apply hr
    rw [← closedRealization_zero_iff δ n k τ h hF c, hc, map_sub, hxy, sub_self]

variable {B : Set (Point I)} (hB : IsClosed B) (hd : Disjoint (over F) B)
local notation "J" => LinearMap.range (SingularSupports.projectedResidue _
  (isClosed_over hF) hB hd k)

/-- Test the orientations only at this pair of supports. -/
def SpansAt : Prop :=
  ∀ b, SingularSupports.extension _ (over_eq_pointsOver hF).le (k + 1)
    (SingularSupports.residueOnLeft _ (isClosed_over hF) hB hd k b) ∈
      Submodule.span ℚ (Set.range (closedOrientation (toricBase I) δ n k τ i)) ⊔
      LinearMap.range (SingularSupports.residue _
        (pointsOver (toricBase I) (Set.range (supportIdeal hF).subschemeι.base)) k)

theorem spansAt_iff :
    SpansAt δ n k τ hF hB hd ↔ J ≤ LinearMap.range L := by
  have he (b) := LinearMap.congr_fun
    (SingularSupports.extension_forget _ (over_eq_pointsOver hF).le (k + 1))
    (SingularSupports.residueOnLeft _ (isClosed_over hF) hB hd k b)
  constructor
  · rintro hs _ ⟨b, rfl⟩
    obtain ⟨c,hc⟩ := (representable_iff_span (toricBase I) δ n k τ i h _).mpr (hs b)
    exact ⟨rationalClassMap δF n c, hc.trans (he b)⟩
  · intro hr b
    apply (representable_iff_span (toricBase I) δ n k τ i h _).mp
    obtain ⟨z,hz⟩ := hr (LinearMap.mem_range_self _ b)
    obtain ⟨c,rfl⟩ := rationalClassMap_surjective δF n z
    exact ⟨c, hz.trans (he b).symm⟩

section Generic

variable [IrreducibleSpace (supportIdeal hF).subscheme]

/-- One nonzero absolute class suffices. This does not assume coverage. -/
theorem closedRealization_injective (hn : n = δF (genericPoint (supportIdeal hF).subscheme))
    {z : RationalChowGroup δF n} (hz : L z ≠ 0) :
    Function.Injective L :=
  IrreducibleChow.injective_of_detected δF n hn L hz

/-- In generic degree it suffices to test one orientation against the
boundary. The converse uses the absence of higher relation carriers. -/
theorem closedRealization_injective_iff_orientation
    (hn : n = δF (genericPoint (supportIdeal hF).subscheme))
    (W : {W : IntegralClosedSubscheme (supportIdeal hF).subscheme // supportDegree δF W = n}) :
    Function.Injective L ↔
      closedOrientation (toricBase I) δ n k τ i W ∉
        LinearMap.range (SingularSupports.residue _
          (pointsOver (toricBase I) (Set.range (supportIdeal hF).subschemeι.base)) k) := by
  let c := (coefficients δF n).symm (Finsupp.single W 1)
  have hc : rationalClassMap δF n c ≠ 0 := by
    have hb : ∀ x, δF x ≤ n := fun x ↦
      (TopDimensionalCycleClass.generic_bound δF x).trans_eq hn.symm
    let _ := TopDimensionalCycleClass.isEmpty_principalRelationData δF n hb
    intro hz
    simp only [rationalClassMap_eq_zero_iff, rationalPrincipalRelations, Set.range_eq_empty,
      Submodule.span_empty, Submodule.mem_bot] at hz
    have he := congrArg (coefficients δF n) hz
    simp [c] at he
  have he := closedRealization_zero_iff δ n k τ h hF c
  simp only [c, LinearEquiv.apply_symm_apply, Finsupp.linearCombination_single, one_smul] at he
  exact ⟨fun hi hw ↦ hc (hi ((he.mpr hw).trans (map_zero L).symm)),
    fun hw ↦ closedRealization_injective δ n k τ h hF hn (z := rationalClassMap δF n c)
      (mt he.mp hw)⟩

/-- The entire original Chow group is identified with J when J is
nonzero and the first support supplies its representatives. -/
def closedChowResidueEquiv (hs : SpansAt δ n k τ hF hB hd) (hne : J ≠ ⊥)
    (hdeg : n = δF (genericPoint (supportIdeal hF).subscheme)) :
    RationalChowGroup δF n ≃ₗ[ℚ] J :=
  IrreducibleChow.equivOfCoverage δF n L J
    ((spansAt_iff δ n k τ h hF hB hd).mp hs) hne hdeg

theorem closedChowResidueEquiv_apply (hs : SpansAt δ n k τ hF hB hd) (hne : J ≠ ⊥)
    (hdeg : n = δF (genericPoint (supportIdeal hF).subscheme)) (z : RationalChowGroup δF n) :
    (closedChowResidueEquiv δ n k τ h hF hB hd hs hne hdeg z).val = L z := rfl

theorem unique_closed_representative (hn : n = δF (genericPoint (supportIdeal hF).subscheme))
    (hs : SpansAt δ n k τ hF hB hd) (hne : J ≠ ⊥)
    (u : J) : ∃! z, L z = u.val := by
  let d := closedChowResidueEquiv δ n k τ h hF hB hd hs hne hn
  exact ⟨d.symm u, congrArg Subtype.val (d.apply_symm_apply u),
    fun z hz ↦ d.eq_symm_apply.mpr (Subtype.ext hz)⟩

include h in
theorem transfer_injective_on_residues {H : Type*} [AddCommGroup H] [Module ℚ H]
    (hn : n = δF (genericPoint (supportIdeal hF).subscheme))
    (P : Betti I (k + 1) →ₗ[ℚ] H)
    (hs : SpansAt δ n k τ hF hB hd) {u : Betti I (k + 1)}
    (hu : u ∈ J) (hp : P u ≠ 0) : Set.InjOn P J :=
  IrreducibleChow.transfer_injective δF n hn L P J
    ((spansAt_iff δ n k τ h hF hB hd).mp hs) hu hp

include h in
/-- On a covered overlap in generic degree, one nonzero residue with
algebraic transfer suffices for the whole transfer test. -/
theorem transfer_algebraic_of_one {Z H : Type*}
    [AddCommGroup Z] [Module ℚ Z] [AddCommGroup H] [Module ℚ H]
    (hn : n = δF (genericPoint (supportIdeal hF).subscheme))
    (cl : Z →ₗ[ℚ] H) (P : Betti I (k + 1) →ₗ[ℚ] H)
    (hs : SpansAt δ n k τ hF hB hd) {v : Betti I (k + 1)}
    (hv : v ∈ J) (hv0 : v ≠ 0) (ha : P v ∈ LinearMap.range cl) :
    (J).map P ≤ LinearMap.range cl := by
  rintro _ ⟨u, hu, rfl⟩
  by_contra hbad
  let Q := (LinearMap.range cl).mkQ.comp P
  have hq : Q u ≠ 0 := fun hz ↦ hbad ((Submodule.Quotient.mk_eq_zero _).mp hz)
  have hi := IrreducibleChow.transfer_injective δF n hn L Q J
    ((spansAt_iff δ n k τ h hF hB hd).mp hs) hu hq
  have hvq : Q v = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ha
  exact hv0 (hi hv (J).zero_mem (hvq.trans (map_zero Q).symm))

include h in
/-- The zero overlap requires no witness. On a nonzero overlap a single
algebraic transfer is necessary and sufficient for the comparison square. -/
theorem readsLeft_iff_one {Z H : Type*}
    [AddCommGroup Z] [Module ℚ Z] [AddCommGroup H] [Module ℚ H]
    (hn : n = δF (genericPoint (supportIdeal hF).subscheme))
    (cl : Z →ₗ[ℚ] H) (P : Betti I (k + 1) →ₗ[ℚ] H)
    (hs : SpansAt δ n k τ hF hB hd) :
    SingularSupports.ReadsLeft _ (isClosed_over hF) hB hd k cl P ↔
      (J ≠ ⊥ → ∃ v ∈ J, v ≠ 0 ∧ P v ∈ LinearMap.range cl) := by
  rw [SingularSupports.readsLeft_iff, LinearMap.range_comp]
  constructor
  · intro hp hne
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨v, hv, hv0, hp ⟨v, hv, rfl⟩⟩
  · intro hex
    by_cases he : J = ⊥
    · rw [he, Submodule.map_bot]
      exact bot_le
    obtain ⟨v, hv, hv0, ha⟩ := hex he
    exact transfer_algebraic_of_one δ n k τ h hF hB hd hn cl P hs hv hv0 ha

open SingularCochains InvolutionSplitting

include h in
/-- At most one transpose sign can occur on an opposite pair covered by
top Chow classes of a single irreducible complex support. -/
theorem supported_sign_dichotomy
    (hn : n = δF (genericPoint (supportIdeal hF).subscheme))
    (hopp : IsClosed (over (DiagonalToric.transpose ℚ '' F)))
    (hdis : Disjoint (over F) (over (DiagonalToric.transpose ℚ '' F)))
    (hs : SpansAt δ n k τ hF hopp hdis) :
    supportedPlus F (k + 1) = ⊥ ∨ supportedMinus F (k + 1) = ⊥ := by
  by_cases hz : supportedPlus F (k + 1) = ⊥
  · exact .inl hz
  right
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
  let S := (cohomologyPullback (swap I) (k + 1)).hom
  have hsa : S a = a := ha.2
  have hpa : average S a = a := by
    rw [average_apply, hsa]
    module
  have haJ := sum_mem_projectedResidue (isClosed_over hF) hopp hdis k ⟨a, ha⟩ 0
  simp only [Submodule.coe_zero, add_zero] at haJ
  have hi := transfer_injective_on_residues δ n k τ h hF hopp hdis hn (average S)
    hs haJ (hpa.symm ▸ ha0)
  apply eq_bot_iff.mpr
  intro b hb
  have hsb : S b = -b := hb.2
  have hbJ := sum_mem_projectedResidue (isClosed_over hF) hopp hdis k 0 ⟨b, hb⟩
  simp only [Submodule.coe_zero, zero_add] at hbJ
  rw [Submodule.mem_bot]
  exact hi hbJ (Submodule.zero_mem _) (by
    rw [map_zero, average_apply, hsb, add_neg_cancel, smul_zero])

end Generic

end HodgeConjecture.ToricSupportedComparison
