module

public import HodgeConjecture.Realization.Chow.Examples.SplitDiagonalAction
public import HodgeConjecture.Realization.Chow.Examples.SplitProbeConvolution
public import HodgeConjecture.Geometry.DiagonalToric
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generating the full residual by a single diagonal orbit

Sign changes isolate unordered endpoints. Doubling one input separates
the orientations over the rationals. The orbit of a residual class spans
the entire off-diagonal subspace exactly when every unequal coefficient
is nonzero. This also applies to two labels.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.SplitDiagonalAction

open SplitChowCorrespondence SplitResidualProbes

universe u

variable (K : Type u) [Field K] {I : Type u} [Fintype I] [DecidableEq I]

def orbitSpan (x : EndAlgebra K I) : Submodule ℚ (EndAlgebra K I) :=
  Submodule.span ℚ (Set.range (fun t : I → ℚˣ ↦ conjugate K t x))

theorem conjugate_mem (t : I → ℚˣ) (x : EndAlgebra K I) :
    conjugate K t x ∈ orbitSpan K x :=
  Submodule.subset_span ⟨t,rfl⟩

theorem orbitSpan_stable (t : I → ℚˣ) {x y : EndAlgebra K I} (h : y ∈ orbitSpan K x) :
    conjugate K t y ∈ orbitSpan K x := by
  induction h using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨s,rfl⟩ := hy
    simpa only [map_mul, AlgEquiv.mul_apply] using conjugate_mem K (t*s) x
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- Double a single label. Its effect on an arrow out of that label
is a factor of one half. -/
def doubleLabel (i : I) : I → ℚˣ :=
  fun s ↦ if s = i then Units.mk0 2 (by decide) else 1

/-- Three times the outgoing part with the loop deleted. -/
def outgoing (i : I) (x : EndAlgebra K I) : EndAlgebra K I :=
  (3 : ℚ) • x - (2 : ℚ) • conjugate K (doubleLabel i) x - conjugate K (flip i) x

theorem outgoing_entries (i s t : I) (x : EndAlgebra K I) :
    matrixAlgEquiv K I (outgoing K i x) t s =
      if s = i ∧ t ≠ i then 3 * matrixAlgEquiv K I x t s else 0 := by
  simp only [outgoing, map_sub, map_smul, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, conjugate_entries]
  by_cases hs : s = i <;> by_cases ht : t = i <;>
    norm_num [doubleLabel, flip, hs, ht] <;> ring

theorem isolate_edge {i j : I} (h : i ≠ j) (x : EndAlgebra K I) :
    outgoing K i x - conjugate K (flip j) (outgoing K i x) =
      (6 * matrixAlgEquiv K I x j i) • edge K i j := by
  apply (matrixAlgEquiv K I).injective
  ext t s
  rw [map_sub, Matrix.sub_apply, conjugate_entries, outgoing_entries,
    map_smul, Matrix.smul_apply, smul_eq_mul, edge_entries]
  by_cases hs : s = i
  · subst s
    by_cases ht : t = j
    · subst t
      norm_num [h, h.symm, flip]
      ring
    · simp [Ne.symm ht, flip, ht, h]
  · simp [hs, Ne.symm hs]

/-- A single ordered edge lies in the orbit span iff its coefficient
was already present. -/
theorem edge_mem_orbitSpan_iff {i j : I} (h : i ≠ j) (x : EndAlgebra K I) :
    edge K i j ∈ orbitSpan K x ↔ matrixAlgEquiv K I x j i ≠ 0 := by
  constructor
  · intro he hz
    have van (y : EndAlgebra K I) (hy : y ∈ orbitSpan K x) :
        matrixAlgEquiv K I y j i = 0 := by
      induction hy using Submodule.span_induction with
      | mem _ hm =>
        obtain ⟨t,rfl⟩ := hm
        rw [conjugate_entries, hz, mul_zero]
      | zero => rw [map_zero, Matrix.zero_apply]
      | add _ _ _ _ hu hv => rw [map_add, Matrix.add_apply, hu, hv, zero_add]
      | smul _ _ _ hu => rw [map_smul, Matrix.smul_apply, hu, smul_zero]
    have bad := van _ he
    simp only [edge_entries, and_self, ite_true, one_ne_zero] at bad
  · intro hn
    let S := orbitSpan K x
    have hx : x ∈ S := by
      simpa only [map_one, AlgEquiv.one_apply] using conjugate_mem K (1 : I → ℚˣ) x
    have ho : outgoing K i x ∈ S := S.sub_mem
      (S.sub_mem (S.smul_mem _ hx) (S.smul_mem _ (conjugate_mem K _ x))) (conjugate_mem K _ x)
    apply (S.smul_mem_iff (mul_ne_zero (by decide : (6 : ℚ) ≠ 0) hn)).mp
    rw [← isolate_edge K h]
    exact S.sub_mem ho (orbitSpan_stable K _ ho)

theorem residual_le_orbitSpan_iff (x : EndAlgebra K I) :
    residual K I ≤ orbitSpan K x ↔ ∀ i j : I, i ≠ j → matrixAlgEquiv K I x j i ≠ 0 := by
  constructor
  · intro H i j h
    apply (edge_mem_orbitSpan_iff K h x).mp
    apply H
    rw [mem_residual_iff]
    intro s
    rw [edge_entries]
    exact ite_eq_right fun v ↦ h (v.1.trans v.2.symm)
  · intro H y hy
    rw [expand_edges K y]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases h : i = j
    · subst j
      rw [(mem_residual_iff K y).mp hy, zero_smul]
      exact Submodule.zero_mem _
    exact Submodule.smul_mem _ _ ((edge_mem_orbitSpan_iff K h x).mpr (H i j h))

theorem orbitSpan_residual_iff {x : EndAlgebra K I} (hx : x ∈ residual K I) :
    orbitSpan K x = residual K I ↔ ∀ i j : I, i ≠ j → matrixAlgEquiv K I x j i ≠ 0 := by
  rw [← residual_le_orbitSpan_iff K x]
  refine ⟨fun he ↦ he.ge, fun h ↦ le_antisymm ?_ h⟩
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨t,rfl⟩
  exact (residual_stable K t x).mpr hx

/-- Every unequal pair occurs in the residual of the all-pairs class. -/
theorem orbitSpan_allPairs (I : Type u) [Fintype I] [DecidableEq I] :
    orbitSpan K (residualProjection K I (allPairs K I)) = residual K I := by
  have hx : residualProjection K I (allPairs K I) ∈ residual K I := by
    rw [← range_residualProjection]
    exact ⟨_,rfl⟩
  rw [orbitSpan_residual_iff K hx]
  intro i j h
  rw [residualProjection_entries, ite_eq_right h.symm, allPairs_entries]
  exact one_ne_zero

/-- Compare linear realizations on the full residual by testing a single orbit. -/
theorem agree_on_orbit_iff {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f g : EndAlgebra K I →ₗ[ℚ] V) :
    (∀ t : I → ℚˣ, f (conjugate K t (residualProjection K I (allPairs K I))) =
      g (conjugate K t (residualProjection K I (allPairs K I)))) ↔
      ∀ x ∈ residual K I, f x = g x := by
  rw [← orbitSpan_allPairs K I]
  constructor
  · intro H
    have hle : orbitSpan K (residualProjection K I (allPairs K I)) ≤ LinearMap.ker (f - g) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨t,rfl⟩
      exact sub_eq_zero.mpr (H t)
    exact fun x hx ↦ sub_eq_zero.mp (hle hx)
  · exact fun H t ↦ H _ (conjugate_mem K t _)

section Comparison

variable (F : Type) [Field F] {J : Type} [Fintype J] [DecidableEq J]

/-- The toric homogeneous coordinates at scale one are precisely the
matrix entries of a conjugate of the all-pairs Chow correspondence. -/
theorem allPairs_orbit_entry (t : J → ℚˣ) (i j : J) :
    matrixAlgEquiv F J (conjugate F t (allPairs F J)) j i =
      ProjectiveToric.evaluate DiagonalWeights.weight ℚ t (DiagonalToric.entry ℚ i j) := by
  rw [conjugate_entries, allPairs_entries, mul_one, DiagonalToric.evaluate_entry]

theorem residual_orbit_entry (t : J → ℚˣ) (i j : J) :
    matrixAlgEquiv F J (conjugate F t (residualProjection F J (allPairs F J))) j i =
      if j = i then 0 else
        ProjectiveToric.evaluate DiagonalWeights.weight ℚ t (DiagonalToric.entry ℚ i j) := by
  rw [conjugate_entries, residualProjection_entries, allPairs_entries,
    DiagonalToric.evaluate_entry]
  split <;> simp

end Comparison

end HodgeConjecture.SplitDiagonalAction

end
