module

public import HodgeConjecture.Realization.ToricChowRepresentatives

/-!
# Detecting the transpose sign of a supported fundamental class

Compare the lift on one support with its pullback on the opposite support.
Their difference is a complement boundary in the positive case, their sum
in the negative case. In generic degree on an irreducible complex support,
coverage lets this single test decide the sign of the entire overlap.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ToricSupportedComparison

open AlgebraicGeometry DiagonalToric SchemeCycles AmbientCycleClass SingularSupports
open SingularCochains

attribute [local instance] toric_noetherian

variable {I : Type} [DecidableEq I] {F : Set (variety ℚ I)}
local notation "A" => over F
local notation "B" => over (DiagonalToric.transpose ℚ '' F)

section Boundary

variable (hA : IsClosed (over F))
  (hB : IsClosed (over (DiagonalToric.transpose ℚ '' F)))
  (hd : Disjoint (over F) (over (DiagonalToric.transpose ℚ '' F))) (k : ℕ)
  (ω : Supported _ (over F) (k + 1))

local notation "S" => ModuleCat.Hom.hom (cohomologyPullback (swap I) (k + 1))
local notation "e" => disjointSupportEquiv _ hA hB hd (k + 1)
local notation "w" => forget _ A (k + 1) ω
local notation "ωₜ" => SingularSupportsPullback.pullback (swap I) (le_of_eq (swap_preimage F)) (k + 1) ω

/-- Opposite local signs in the boundary give equal absolute classes. -/
theorem difference_boundary_iff :
    e (ω, -ωₜ) ∈ LinearMap.range (residue _ (A ∪ B) k) ↔ S w = w := by
  rw [LinearMap.mem_range, exists_residue_iff, forget_disjointSupportEquiv]
  change w + forget _ B (k + 1) (-ωₜ) = 0 ↔ _
  have he : forget _ B (k + 1) ωₜ = S w := LinearMap.congr_fun
    (SingularSupportsPullback.pullback_forget (swap I) (le_of_eq (swap_preimage F)) (k + 1)) ω
  rw [map_neg, he, ← sub_eq_add_neg, sub_eq_zero, eq_comm]

/-- Equal local signs in the boundary give opposite absolute classes. -/
theorem sum_boundary_iff :
    e (ω, ωₜ) ∈ LinearMap.range (residue _ (A ∪ B) k) ↔ S w = -w := by
  rw [LinearMap.mem_range, exists_residue_iff, forget_disjointSupportEquiv]
  change w + forget _ B (k + 1) ωₜ = 0 ↔ _
  have he : forget _ B (k + 1) ωₜ = S w := LinearMap.congr_fun
    (SingularSupportsPullback.pullback_forget (swap I) (le_of_eq (swap_preimage F)) (k + 1)) ω
  rw [he, add_comm w (S w), ← eq_neg_iff_add_eq_zero]

end Boundary

variable [Fintype I] (δ : DimensionFunction (variety ℂ I)) (n : ℤ) (k : ℕ)
  (τ : Representatives (toricBase I) δ n (k + 1))
  (h : HasResidues (toricBase I) δ n k τ) (hF : IsClosed F)
  [IrreducibleSpace (supportIdeal hF).subscheme]

local notation "S" => ModuleCat.Hom.hom (cohomologyPullback (swap I) (k + 1))
local notation "i" => Scheme.IdealSheafData.subschemeι (supportIdeal hF)
local notation "δF" => DimensionFunction.comapClosedImmersion δ i
local notation "η" => genericPoint (Scheme.IdealSheafData.subscheme (supportIdeal hF))

/-- The chosen orientation of the reduced generic closure, with support
transported back to the inverse image of the rational locus. -/
def fundamentalLift (hn : n = δF η) : Supported _ A (k + 1) :=
  extension _ (over_eq_pointsOver hF).ge (k + 1)
    (closedOrientation (toricBase I) δ n k τ i
      ⟨pointSupport _ η, by simp [supportDegree, hn]⟩)

variable (hn : n = DimensionFunction.comapClosedImmersion δ (supportIdeal hF).subschemeι
  (genericPoint (supportIdeal hF).subscheme))
local notation "Ω" => fundamentalLift δ n k τ hF hn
local notation "α" => forget _ A (k + 1) Ω
local notation "L" => closedRealization δ n k τ h hF

theorem forget_fundamentalLift :
    α = L (OpenCycleClass.fundamentalClass δF n (pointSupport _ η)
      (by simp [supportDegree, hn])) := by
  let W : {W : IntegralClosedSubscheme (supportIdeal hF).subscheme // supportDegree δF W = n} :=
    ⟨pointSupport _ η, by simp [supportDegree, hn]⟩
  let c := (coefficients δF n).symm (Finsupp.single W 1)
  have hc : (c : Cycles (supportIdeal hF).subscheme ℚ) = fundamentalCycle ℚ W.val :=
    Finsupp.supportedEquivFinsupp_symm_single _ W 1
  have he := closed_cycle_formula (toricBase I) δ n k τ i h c
  simp only [c, LinearEquiv.apply_symm_apply, Finsupp.linearCombination_single, one_smul] at he
  have hg : rationalClassMap δF n c = OpenCycleClass.fundamentalClass δF n W.val W.property :=
    congrArg (rationalClassMap δF n) (Subtype.ext hc)
  change _ = L (OpenCycleClass.fundamentalClass δF n W.val W.property)
  rw [← hg]
  unfold fundamentalLift
  rw [← LinearMap.comp_apply, extension_forget]
  exact he.symm

variable (hB : IsClosed (over (DiagonalToric.transpose ℚ '' F)))
  (hd : Disjoint (over F) (over (DiagonalToric.transpose ℚ '' F)))
  (hs : SpansAt δ n k τ hF hB hd)
local notation "J" => LinearMap.range (projectedResidue _ (isClosed_over hF) hB hd k)

include h hn hB hd hs in
theorem overlap_le_fundamental : J ≤ Submodule.span ℚ {α} := by
  intro u hu
  obtain ⟨z, rfl⟩ := (spansAt_iff δ n k τ h hF hB hd).mp hs hu
  obtain ⟨r, hr⟩ := IrreducibleChow.generated δF n hn z
  exact Submodule.mem_span_singleton.mpr ⟨r, by
    rw [forget_fundamentalLift δ n k τ h hF hn, ← map_smul, hr]⟩

include h hn hB hd hs in
theorem fundamental_mem_of_overlap {u : Betti I (k + 1)} (hu : u ∈ J) (hu0 : u ≠ 0) :
    α ≠ 0 ∧ α ∈ Submodule.span ℚ {u} := by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
    (overlap_le_fundamental δ n k τ h hF hn hB hd hs hu)
  rw [← hr] at hu0 ⊢
  have hr0 := smul_ne_zero_iff.mp hu0
  exact ⟨hr0.2, Submodule.mem_span_singleton.mpr ⟨r⁻¹, inv_smul_smul₀ hr0.1 _⟩⟩

include h hn hB hd hs in
/-- With a nonzero overlap the fundamental class itself is a canonical
test for the target comparison. -/
theorem readsLeft_iff_fundamental {Z H : Type*}
    [AddCommGroup Z] [Module ℚ Z] [AddCommGroup H] [Module ℚ H]
    (cl : Z →ₗ[ℚ] H) (P : Betti I (k + 1) →ₗ[ℚ] H) (hne : J ≠ ⊥) :
    ReadsLeft _ (isClosed_over hF) hB hd k cl P ↔ P α ∈ LinearMap.range cl := by
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨h0, hm⟩ := fundamental_mem_of_overlap δ n k τ h hF hn hB hd hs hu hu0
  have ha : α ∈ J := ((Submodule.span_singleton_le_iff_mem _ _).mpr hu) hm
  constructor
  · rw [readsLeft_iff, LinearMap.range_comp]
    exact fun hp ↦ hp ⟨_, ha, rfl⟩
  · exact fun hp ↦ (readsLeft_iff_one δ n k τ h hF hB hd hn cl P hs).mpr
      (fun _ ↦ ⟨_, ha, h0, hp⟩)

local notation "E" => disjointSupportEquiv _ (isClosed_over hF) hB hd (k + 1)
local notation "Ωₜ" => SingularSupportsPullback.pullback (swap I) (le_of_eq (swap_preimage F)) (k + 1) Ω

include h hn hB hd hs in
theorem supportedPlus_iff_difference :
    supportedPlus F (k + 1) ≠ ⊥ ↔
      α ≠ 0 ∧ E (Ω, -Ωₜ) ∈ LinearMap.range (residue _ (A ∪ B) k) := by
  rw [difference_boundary_iff]
  constructor
  · intro hne
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hj := sum_mem_projectedResidue (isClosed_over hF) hB hd k ⟨u, hu⟩ 0
    simp only [Submodule.coe_zero, add_zero] at hj
    obtain ⟨h0, hm⟩ := fundamental_mem_of_overlap δ n k τ h hF hn hB hd hs hj hu0
    exact ⟨h0, (show α ∈ supportedPlus F (k + 1) from
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hu) hm).2⟩
  · rintro ⟨h0, he⟩ hz
    have ha : α ∈ supportedPlus F (k + 1) := ⟨⟨Ω, rfl⟩, he⟩
    rw [hz, Submodule.mem_bot] at ha
    exact h0 ha

include h hn hB hd hs in
theorem supportedMinus_iff_sum :
    supportedMinus F (k + 1) ≠ ⊥ ↔
      α ≠ 0 ∧ E (Ω, Ωₜ) ∈ LinearMap.range (residue _ (A ∪ B) k) := by
  rw [sum_boundary_iff]
  constructor
  · intro hne
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hj := sum_mem_projectedResidue (isClosed_over hF) hB hd k 0 ⟨u, hu⟩
    simp only [Submodule.coe_zero, zero_add] at hj
    obtain ⟨h0, hm⟩ := fundamental_mem_of_overlap δ n k τ h hF hn hB hd hs hj hu0
    exact ⟨h0, (show α ∈ supportedMinus F (k + 1) from
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hu) hm).2⟩
  · rintro ⟨h0, he⟩ hz
    have ha : α ∈ supportedMinus F (k + 1) := ⟨⟨Ω, rfl⟩, he⟩
    rw [hz, Submodule.mem_bot] at ha
    exact h0 ha

include h hn hB hd hs in
/-- A linear measurement that is nonzero on the sum excludes the
negative sign. No global invariance of the measurement is required. -/
theorem supportedMinus_eq_bot_of_sum {H : Type*} [AddCommGroup H] [Module ℚ H]
    (P : Betti I (k + 1) →ₗ[ℚ] H) (hp : P α + P (S α) ≠ 0) :
    supportedMinus F (k + 1) = ⊥ := by
  by_contra hne
  have hz := ((supportedMinus_iff_sum δ n k τ h hF hn hB hd hs).mp hne).2
  rw [sum_boundary_iff] at hz
  exact hp (by rw [hz, map_neg, add_neg_cancel])

include h hn hB hd hs in
theorem supportedPlus_eq_bot_of_difference {H : Type*} [AddCommGroup H] [Module ℚ H]
    (P : Betti I (k + 1) →ₗ[ℚ] H) (hp : P α ≠ P (S α)) :
    supportedPlus F (k + 1) = ⊥ := by
  by_contra hne
  have hz := ((supportedPlus_iff_difference δ n k τ h hF hn hB hd hs).mp hne).2
  rw [difference_boundary_iff] at hz
  exact hp (congrArg P hz.symm)

end HodgeConjecture.ToricSupportedComparison
