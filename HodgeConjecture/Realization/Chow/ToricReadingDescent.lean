module

public import HodgeConjecture.Realization.Chow.ToricSignedSample
public import HodgeConjecture.LinearAlgebra.RestrictedVariations
import Mathlib.Tactic.Abel

/-!
# Descent of toric readings through a linear comparison

Inside a stable residual subspace the kernel must itself be stable for
the flips and reversal to descend. Remove its signed lines before taking
coefficients. The resulting representative is determined on the image,
even though its extension outside the image involves a choice.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ToricDetection

open SplitChowCorrespondence SplitResidualProbes SplitChowTranspose SplitDiagonalAction
open RestrictedVariations

universe u

variable (K : Type u) [Field K] {I : Type u} [Fintype I] [DecidableEq I]
    (U : Submodule ℚ (EndAlgebra K I))
    {H : Type*} [AddCommGroup H] [Module ℚ H] (L : EndAlgebra K I →ₗ[ℚ] H)

local notation "N" => U ⊓ LinearMap.ker L
local notation "P" => signedProjection K N

/-- Remove the invisible signed lines from any section of L on U. -/
def recover : H →ₗ[ℚ] EndAlgebra K I :=
  (1 - P).comp (exists_section L U).choose

def exchange : Module.End ℚ H := L.comp ((reverseMap K).comp (recover K U L))

def readings : H →ₗ[ℚ] (I → I → ℚ) :=
  LinearMap.pi fun i ↦ LinearMap.pi fun j ↦ (pairReading K i j).comp (recover K U L)

theorem readings_apply (y : H) (i j : I) :
    readings K U L y i j = pairReading K i j (recover K U L y) := rfl

variable (hu : U ≤ residual K I) (hs : Stable K U)
  (hn : Stable K (U ⊓ LinearMap.ker L))

include hu hn

private theorem projection_range : LinearMap.range P = N :=
  (range_signedProjection_iff K N (inf_le_left.trans hu)).mpr hn

/-- On the image there is no dependence on the initial section. -/
theorem recover_apply {x : EndAlgebra K I} (hx : x ∈ U) :
    recover K U L (L x) = x - P x := by
  let y := (exists_section L U).choose (L x)
  obtain ⟨hy, he⟩ := (exists_section L U).choose_spec x hx
  have h : x - y ∈ LinearMap.range P := by
    rw [projection_range K U L hu hn]
    refine ⟨U.sub_mem hx hy, ?_⟩
    change L (x - y) = 0
    rw [map_sub, sub_eq_zero]
    exact he.symm
  have hfix := (LinearMap.IsIdempotentElem.mem_range_iff (signedProjection_idempotent K N)).mp h
  rw [map_sub] at hfix
  change y - P y = _
  calc
    y - P y = x - P x + ((P x - P y) - (x - y)) := by abel
    _ = _ := by rw [hfix, sub_self, add_zero]

theorem recover_section : SectionOn L (recover K U L) U := by
  intro x hx
  have hp : P x ∈ N := (projection_range K U L hu hn).le (LinearMap.mem_range_self P x)
  rw [recover_apply K U L hu hn hx]
  exact ⟨U.sub_mem hx hp.1, by rw [map_sub, LinearMap.mem_ker.mp hp.2, sub_zero]⟩

/-- Transport of reversal is forced on the image. -/
theorem exchange_apply {x : EndAlgebra K I} (hx : x ∈ U) :
    exchange K U L (L x) = L (reverseMap K x) := by
  have hp : P x ∈ N := (projection_range K U L hu hn).le (LinearMap.mem_range_self P x)
  rw [exchange, LinearMap.comp_apply, LinearMap.comp_apply, recover_apply K U L hu hn hx,
    map_sub, map_sub, LinearMap.mem_ker.mp (hn.2 _ hp).2, sub_zero]

omit hn in
include hs in
/-- Exact criterion for ambient linear maps implementing all generators
on L(U). No group law outside L(U) is asserted. -/
theorem stable_kernel_iff :
    Stable K N ↔ ∃ (F : I → Module.End ℚ H) (T : Module.End ℚ H),
      (∀ t : I, ∀ x ∈ U, F t (L x) = L (conjugate K (SplitDiagonalAction.flip t) x)) ∧
      (∀ x ∈ U, T (L x) = L (reverseMap K x)) := by
  constructor
  · intro h
    refine ⟨fun t ↦ L.comp ((conjugate K (SplitDiagonalAction.flip t)).toLinearEquiv.toLinearMap.comp
      (recover K U L)), exchange K U L, ?_, fun _ hx ↦ exchange_apply K U L hu h hx⟩
    intro t x hx
    have hp : P x ∈ N := (projection_range K U L hu h).le (LinearMap.mem_range_self P x)
    change L (conjugate K (SplitDiagonalAction.flip t) (recover K U L (L x))) = _
    rw [recover_apply K U L hu h hx, map_sub, map_sub, LinearMap.mem_ker.mp (h.1 t _ hp).2,
      sub_zero]
  · rintro ⟨F,T,hf,ht⟩
    constructor
    · rintro t x ⟨hx,hz⟩
      refine ⟨hs.1 t x hx, LinearMap.mem_ker.mpr ?_⟩
      rw [← hf t x hx, LinearMap.mem_ker.mp hz, map_zero]
    · rintro x ⟨hx,hz⟩
      refine ⟨hs.2 x hx, LinearMap.mem_ker.mpr ?_⟩
      rw [← ht x hx, LinearMap.mem_ker.mp hz, map_zero]

include hs in
theorem recover_exchange {y : H} (hy : y ∈ U.map L) :
    recover K U L (exchange K U L y) = reverseMap K (recover K U L y) := by
  obtain ⟨x,hx,rfl⟩ := hy
  rw [exchange_apply K U L hu hn hx, recover_apply K U L hu hn (hs.2 x hx),
    recover_apply K U L hu hn hx, map_sub, signedProjection_reverseMap]

include hs in
/-- The whole family of alternating coordinates detects precisely the
fixed part on the comparison image. -/
theorem readings_zero_iff {y : H} (hy : y ∈ U.map L) :
    readings K U L y = 0 ↔ exchange K U L y = y := by
  constructor
  · intro h
    have hz : reverseMap K (recover K U L y) = recover K U L y :=
      (pairReading_zero_iff K _).mp fun i j _ ↦ congrFun (congrFun h i) j
    obtain ⟨x,hx,rfl⟩ := hy
    change L (reverseMap K (recover K U L (L x))) = L x
    rw [hz, (recover_section K U L hu hn x hx).2]
  · intro h
    have he := recover_exchange K U L hu hs hn hy
    rw [h] at he
    funext i j
    by_cases hij : i = j
    · subst j
      exact pairReading_diagonal K i _
    exact (pairReading_zero_iff K _).mpr he.symm i j hij

/-- The original coefficient is independent of the representative on
every cubic line with nonzero realization. -/
theorem readings_of_ne_zero {i j : I} (hij : i ≠ j) (hc : L (cubic K i j) ≠ 0)
    {x : EndAlgebra K I} (hx : x ∈ U) :
    readings K U L (L x) i j = pairReading K i j x := by
  have hp : P x ∈ N := (projection_range K U L hu hn).le (LinearMap.mem_range_self P x)
  have hz : pairReading K i j (P x) = 0 := by
    by_contra h
    exact hc (LinearMap.mem_ker.mp (cubic_mem_of_pairReading K hn hp hij h).2)
  rw [readings_apply, recover_apply K U L hu hn hx, map_sub, hz, sub_zero]

/-- A selected cubic coefficient descends exactly when its line survives. -/
theorem coefficient_descends_iff {i j : I} (hij : i ≠ j) (hc : cubic K i j ∈ U) :
    (∃ w : H →ₗ[ℚ] ℚ, ∀ x ∈ U, w (L x) = pairReading K i j x) ↔ L (cubic K i j) ≠ 0 := by
  constructor
  · rintro ⟨w,hw⟩ h
    have he := hw _ hc
    rw [h, map_zero, pairReading_cubic K hij] at he
    exact zero_ne_one he
  · intro h
    exact ⟨(pairReading K i j).comp (recover K U L),
      fun _ hx ↦ readings_of_ne_zero K U L hu hn hij h hx⟩

include hs in
theorem exchange_twice {y : H} (hy : y ∈ U.map L) :
    exchange K U L (exchange K U L y) = y := by
  obtain ⟨x,hx,rfl⟩ := hy
  rw [exchange_apply K U L hu hn hx, exchange_apply K U L hu hn (hs.2 _ hx), reverse_reverse]

include hs in
/-- Removing the kernel resets every invisible coordinate to zero. -/
theorem readings_of_zero {i j : I} (hij : i ≠ j) (hc : L (cubic K i j) = 0)
    {x : EndAlgebra K I} (hx : x ∈ U) :
    readings K U L (L x) i j = 0 := by
  let V := U ⊓ LinearMap.ker P
  have hk := stable_ker_signedProjection K N
  have hv : Stable K V :=
    ⟨fun t z hz ↦ ⟨hs.1 t z hz.1, hk.1 t z hz.2⟩, fun z hz ↦ ⟨hs.2 z hz.1, hk.2 z hz.2⟩⟩
  have hr : recover K U L (L x) ∈ V := by
    refine ⟨(recover_section K U L hu hn x hx).1, LinearMap.mem_ker.mpr ?_⟩
    rw [recover_apply K U L hu hn hx, map_sub, sub_eq_zero]
    exact (LinearMap.congr_fun (signedProjection_idempotent K N) x).symm
  by_contra h
  have hv' := cubic_mem_of_pairReading K hv hr hij h
  have hm : cubic K i j ∈ N := ⟨hv'.1, hc⟩
  have hz : P (cubic K i j) = 0 := hv'.2
  rw [signedProjection_cubic K N hij, selectedProbe, ite_eq_left hm] at hz
  have he := pairReading_cubic K hij
  rw [hz, map_zero] at he
  exact zero_ne_one he

end HodgeConjecture.ToricDetection
