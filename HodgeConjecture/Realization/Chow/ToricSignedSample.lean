module

public import HodgeConjecture.Realization.Chow.ToricPairReading
public import HodgeConjecture.Realization.Chow.ToricSignedExchange
import Mathlib.Algebra.Module.Submodule.Union

/-!
# One sample for all selected signed lines

Over the rationals, a finite collection of readings that are individually
nonzero on a subspace can be made nonzero simultaneously. Flip differences
and reversal then recover all selected lines from this one sample.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.SplitResidualProbes

open SplitChowCorrespondence

universe u

variable (K : Type u) [Field K] {I : Type u} [Fintype I] [DecidableEq I]
    (U V : Submodule ℚ (EndAlgebra K I))

/-- Each signed probe contained in U has nonzero reading on x. -/
def FullSample (x : EndAlgebra K I) : Prop :=
  ∀ i j : I, i ≠ j →
    (quadratic K i j ∈ U → symmetricReading K i j x ≠ 0) ∧
    (cubic K i j ∈ U → pairReading K i j x ≠ 0)

/-- No stability is needed to avoid the finitely many proper kernels in U.
The family of selected probes may be empty. -/
theorem exists_fullSample : ∃ x ∈ U, FullSample K U x := by
  let S := {p : I × I × Bool // p.1 ≠ p.2.1 ∧
    (if p.2.2 then cubic K p.1 p.2.1 else quadratic K p.1 p.2.1) ∈ U}
  let F : S → Module.Dual ℚ (EndAlgebra K I) := fun p ↦
    if p.val.2.2 then pairReading K p.val.1 p.val.2.1 else symmetricReading K p.val.1 p.val.2.1
  have h : ∀ p, ∃ x ∈ U, F p x ≠ 0 := by
    rintro ⟨⟨i,j,b⟩, hij, hm⟩
    cases b
    · exact ⟨quadratic K i j, hm, (symmetricReading_quadratic K hij).trans_ne one_ne_zero⟩
    · exact ⟨cubic K i j, hm, (pairReading_cubic K hij).trans_ne one_ne_zero⟩
  obtain ⟨x, hx, he⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists U F h
  exact ⟨x, hx, fun i j hij ↦ ⟨fun hq ↦ he ⟨(i,j,false), hij, hq⟩,
    fun hc ↦ he ⟨(i,j,true), hij, hc⟩⟩⟩

/-- Containment in any stable V can be tested on a single sample. -/
theorem le_iff_fullSample (hu : U ≤ residual K I) (hs : Stable K U) (hv : Stable K V) :
    U ≤ V ↔ ∃ x ∈ U, x ∈ V ∧ FullSample K U x := by
  constructor
  · intro h
    obtain ⟨x, hx, he⟩ := exists_fullSample K U
    exact ⟨x, hx, h hx, he⟩
  · rintro ⟨x, _, hx, he⟩
    rw [stable_eq_span K hu hs.1 hs.2]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j,hij,rfl | rfl⟩, hm⟩
    · exact quadratic_mem_of_symmetricReading K hv hx hij ((he i j hij).1 hm)
    · exact cubic_mem_of_pairReading K hv hx hij ((he i j hij).2 hm)

theorem stable_ker_signedProjection : Stable K (LinearMap.ker (signedProjection K U)) := by
  constructor
  · intro t z hz
    rw [LinearMap.mem_ker, signedProjection_flip, LinearMap.mem_ker.mp hz, map_zero]
  · intro z hz
    rw [LinearMap.mem_ker, signedProjection_reverseMap, LinearMap.mem_ker.mp hz, map_zero]

/-- A single input can be chosen before U is known. Selection preserves
a nonzero coefficient on each line that U retains. -/
theorem fullSample_signedProjection (hu : U ≤ residual K I)
    {x : EndAlgebra K I} (hx : FullSample K (residual K I) x) :
    FullSample K U (signedProjection K U x) := by
  let P := signedProjection K U
  have hk := stable_ker_signedProjection K U
  have hker : x - P x ∈ LinearMap.ker P := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact (LinearMap.congr_fun (signedProjection_idempotent K U) x).symm
  intro i j hij
  constructor
  · intro hq hz
    have hn : symmetricReading K i j (x - P x) ≠ 0 := by
      rw [map_sub, show symmetricReading K i j (P x) = 0 from hz, sub_zero]
      exact (hx i j hij).1 (hu hq)
    have he := LinearMap.mem_ker.mp (quadratic_mem_of_symmetricReading K hk hker hij hn)
    rw [signedProjection_quadratic K U hij, selectedProbe, ite_eq_left hq] at he
    have h := symmetricReading_quadratic K hij
    rw [he, map_zero] at h
    exact zero_ne_one h
  · intro hc hz
    have hn : pairReading K i j (x - P x) ≠ 0 := by
      rw [map_sub, show pairReading K i j (P x) = 0 from hz, sub_zero]
      exact (hx i j hij).2 (hu hc)
    have he := LinearMap.mem_ker.mp (cubic_mem_of_pairReading K hk hker hij hn)
    rw [signedProjection_cubic K U hij, selectedProbe, ite_eq_left hc] at he
    have h := pairReading_cubic K hij
    rw [he, map_zero] at h
    exact zero_ne_one h

end HodgeConjecture.SplitResidualProbes
