module

public import HodgeConjecture.Realization.Chow.Examples.SplitChowAlgebra
public import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Generating the whole residual space on a finite split scheme

Subtract the two flat pullbacks of each point class to ordered pairs.
These differences vanish along the diagonal. Local intersection of two
different tests picks out their unordered edge with coefficient −1.
A third factor distinguishes the two orientations, so one can reconstruct
every ordered off-diagonal point separately. All sums allow empty sets.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.SplitResidualProbes

open SplitChowCorrespondence SplitZeroCycles

universe u

variable (K : Type u) [Field K] (I : Type u) [Fintype I] [DecidableEq I]

/-- Actual restriction of a rational pair class to the split diagonal. -/
def restrictDiagonal : EndAlgebra K I →ₗ[ℚ] Chow K I ℚ :=
  chowPullback K ℚ (fun i : I ↦ (i, i))

/-- The whole subspace supported away from the diagonal. -/
def residual : Submodule ℚ (EndAlgebra K I) := LinearMap.ker (restrictDiagonal K I)

variable {I}

theorem mem_residual_iff (x : EndAlgebra K I) :
    x ∈ residual K I ↔ ∀ i, matrixAlgEquiv K I x i i = 0 := by
  rw [residual, LinearMap.mem_ker, ← (chowCoordinates K I ℚ).injective.eq_iff,
    map_zero, funext_iff]
  exact forall_congr' fun i ↦
    Eq.congr_left (chowCoordinates_pullback K ℚ (fun s : I ↦ (s,s)) x i)

/-- Local intersection on pair cycles, computed with the diagonal of the pair scheme. -/
def meet (x y : EndAlgebra K I) : EndAlgebra K I := chowIntersection K ℚ x y

theorem meet_entries (x y : EndAlgebra K I) (i j : I) :
    matrixAlgEquiv K I (meet K x y) j i =
      matrixAlgEquiv K I x j i * matrixAlgEquiv K I y j i :=
  chowCoordinates_intersection K ℚ x y (i,j)

theorem meet_mem_residual {x : EndAlgebra K I} (hx : x ∈ residual K I) (y : EndAlgebra K I) :
    meet K x y ∈ residual K I := by
  rw [mem_residual_iff] at hx ⊢
  intro i
  rw [meet_entries, hx, zero_mul]

/-- A geometric difference test attached to a sheet. -/
def probe (i : I) : EndAlgebra K I :=
  let z := classMap K I ℚ (pointCycle K I ℚ i)
  chowPullback K ℚ (Prod.fst : I × I → I) z - chowPullback K ℚ (Prod.snd : I × I → I) z

theorem probe_entries (i j k : I) :
    matrixAlgEquiv K I (probe K i) k j =
      (if i = j then 1 else 0) - (if i = k then 1 else 0) := by
  change chowCoordinates K (I × I) ℚ (probe K i) (j,k) = _
  unfold probe
  dsimp only
  rw [map_sub, Pi.sub_apply, chowCoordinates_pullback, chowCoordinates_pullback,
    chowCoordinates_pointCycle]
  simp [Pi.single_apply, eq_comm]

theorem probe_mem_residual (i : I) : probe K i ∈ residual K I := by
  rw [mem_residual_iff]
  intro j
  rw [probe_entries, sub_self]

def quadratic (i j : I) : EndAlgebra K I := meet K (probe K i) (probe K j)

def cubic (i j : I) : EndAlgebra K I := meet K (quadratic K i j) (probe K i)

/-- The point-pair class with source i and target j. -/
def edge (i j : I) : EndAlgebra K I := pointCorrespondence K i j

theorem edge_entries (i j s t : I) :
    matrixAlgEquiv K I (edge K i j) t s = if i = s ∧ j = t then 1 else 0 := by
  rw [matrixAlgEquiv_apply, edge, matrixCoordinates_pointCorrespondence,
    Matrix.single_apply]
  simp only [and_comm]

/-- The negative sum of the two orientations of a single edge. -/
theorem quadratic_eq {i j : I} (h : i ≠ j) :
    quadratic K i j = -(edge K i j + edge K j i) := by
  apply (matrixAlgEquiv K I).injective
  ext t s
  rw [quadratic, meet_entries, probe_entries, probe_entries, map_neg, map_add,
    Matrix.neg_apply, Matrix.add_apply, edge_entries, edge_entries]
  by_cases hi : i = s
  · subst s
    simp only [h.symm, ite_false, ite_true, true_and, false_and]
    by_cases hj : j = t
    · subst t
      simp [h]
    · simp [hj]
  · by_cases hj : j = s
    · subst s
      by_cases ht : i = t
      · subst t
        simp [h, h.symm]
      · simp [h, ht]
    · by_cases ht : i = t
      · subst t
        simp [hi, hj, h.symm]
      · simp [hi, hj, ht]

/-- The difference of the two orientations. -/
theorem cubic_eq {i j : I} (h : i ≠ j) :
    cubic K i j = edge K j i - edge K i j := by
  apply (matrixAlgEquiv K I).injective
  ext t s
  rw [cubic, meet_entries, quadratic_eq K h, map_neg, map_add, map_sub, Matrix.neg_apply,
    Matrix.add_apply, Matrix.sub_apply, probe_entries, edge_entries, edge_entries]
  by_cases hs : i = s
  · subst s
    by_cases ht : i = t
    · subst t
      simp [h.symm]
    · simp [h.symm, ht]
  · by_cases ht : i = t
    · subst t
      simp [hs]
    · simp [hs, ht]

/-- Ordered point reconstruction uses two products of degree at most three. -/
theorem edge_reconstruction {i j : I} (h : i ≠ j) :
    edge K i j = (-1 / 2 : ℚ) • (quadratic K i j + cubic K i j) := by
  rw [quadratic_eq K h, cubic_eq K h]
  module

theorem expand_edges (x : EndAlgebra K I) :
    x = ∑ j, ∑ i, matrixAlgEquiv K I x j i • edge K i j := by
  apply (matrixAlgEquiv K I).injective
  simp only [map_sum, map_smul, edge, matrixAlgEquiv_apply,
    matrixCoordinates_pointCorrespondence, Matrix.smul_single, smul_eq_mul, mul_one]
  exact Matrix.matrix_eq_sum_single _

/-- A uniform expression for every residual class, with the diagonal
terms already zero because of the coefficients. -/
theorem reconstruct {x : EndAlgebra K I} (hx : x ∈ residual K I) :
    x = ∑ j, ∑ i, matrixAlgEquiv K I x j i •
      ((-1 / 2 : ℚ) • (quadratic K i j + cubic K i j)) := by
  refine (expand_edges K x).trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : i = j
  · subst j
    rw [(mem_residual_iff K x).mp hx, zero_smul, zero_smul]
  · rw [edge_reconstruction K h]

/-- Distinct-sheet products already suffice, so the generating set is
empty when there is at most one sheet. -/
def generators (I : Type u) [Fintype I] : Set (EndAlgebra K I) :=
  {x | ∃ i j : I, i ≠ j ∧ (x = quadratic K i j ∨ x = cubic K i j)}

theorem residual_eq_span :
    residual K I = Submodule.span ℚ (generators K I) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    rw [expand_edges K x]
    apply Submodule.sum_mem
    intro j _
    apply Submodule.sum_mem
    intro i _
    by_cases h : i = j
    · subst j
      rw [(mem_residual_iff K x).mp hx, zero_smul]
      exact Submodule.zero_mem _
    · rw [edge_reconstruction K h]
      apply Submodule.smul_mem
      apply Submodule.smul_mem
      apply Submodule.add_mem
      · exact Submodule.subset_span (show quadratic K i j ∈ generators K I from
          ⟨i, j, h, Or.inl rfl⟩)
      · exact Submodule.subset_span (show cubic K i j ∈ generators K I from
          ⟨i, j, h, Or.inr rfl⟩)
  · rintro x ⟨i, j, _, h⟩
    have hq : quadratic K i j ∈ residual K I :=
      meet_mem_residual K (probe_mem_residual K i) _
    rcases h with rfl | rfl
    · exact hq
    · exact meet_mem_residual K hq _

theorem residual_le (S : Submodule ℚ (EndAlgebra K I))
    (hp : ∀ i : I, probe K i ∈ S)
    (hm : ∀ x ∈ S, ∀ y ∈ S, meet K x y ∈ S) :
    residual K I ≤ S := by
  rw [residual_eq_span K, Submodule.span_le]
  rintro x ⟨i, j, _, h⟩
  have hq : quadratic K i j ∈ S := hm _ (hp i) _ (hp j)
  rcases h with rfl | rfl
  · exact hq
  · exact hm _ hq _ (hp i)

/-- The residual space is the least rational subspace containing all
sheet differences and closed under local intersection. -/
theorem residual_isLeast :
    IsLeast {S : Submodule ℚ (EndAlgebra K I) |
      (∀ i : I, probe K i ∈ S) ∧ (∀ x ∈ S, ∀ y ∈ S, meet K x y ∈ S)}
      (residual K I) :=
  ⟨⟨probe_mem_residual K, fun _ hx y _ ↦ meet_mem_residual K hx y⟩,
    fun S h ↦ residual_le K S h.1 h.2⟩

theorem residual_eq_bot [Subsingleton I] : residual K I = ⊥ := by
  rw [residual_eq_span K]
  have h : generators K I = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨i,j,hij,_⟩
    exact hij (Subsingleton.elim _ _)
  rw [h, Submodule.span_empty]

/-- Alternating sum of the six directed entries of a triangle. -/
def triangle (i j k : I) : EndAlgebra K I →ₗ[ℚ] ℚ where
  toFun x :=
    let M := matrixAlgEquiv K I x
    M j i + M k j + M i k - (M i j + M j k + M k i)
  map_add' x y := by
    simp only [map_add, Matrix.add_apply]
    ring
  map_smul' r x := by
    simp only [map_smul, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

theorem triangle_apply (i j k : I) (x : EndAlgebra K I) :
    triangle K i j k x =
      matrixAlgEquiv K I x j i + matrixAlgEquiv K I x k j + matrixAlgEquiv K I x i k -
      (matrixAlgEquiv K I x i j + matrixAlgEquiv K I x j k + matrixAlgEquiv K I x k i) := rfl

theorem triangle_probe (i j k s : I) : triangle K i j k (probe K s) = 0 := by
  simp only [triangle_apply, probe_entries]
  ring

theorem triangle_quadratic (i j k s t : I) :
    triangle K i j k (quadratic K s t) = 0 := by
  simp only [triangle_apply, quadratic, meet_entries, probe_entries]
  ring

theorem triangle_edge {i j k : I} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    triangle K i j k (edge K i j) = 1 := by
  simp only [triangle_apply, edge_entries]
  simp [hij, hjk, hki.symm]

/-- With three distinct sheets, no linear combination of single tests and
quadratic intersections can recover every off-diagonal class. -/
theorem degree_two_lt_residual {i j k : I} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    Submodule.span ℚ {x | (∃ s : I, x = probe K s) ∨ (∃ s t : I, x = quadratic K s t)} <
      residual K I := by
  refine lt_of_le_not_ge (Submodule.span_le.mpr ?_) ?_
  · rintro x (⟨s,rfl⟩ | ⟨s,t,rfl⟩)
    · exact probe_mem_residual K s
    · exact meet_mem_residual K (probe_mem_residual K s) _
  · intro h
    have ht : residual K I ≤ LinearMap.ker (triangle K i j k) := by
      refine h.trans (Submodule.span_le.mpr ?_)
      rintro x (⟨s,rfl⟩ | ⟨s,t,rfl⟩)
      · exact triangle_probe K i j k s
      · exact triangle_quadratic K i j k s t
    have he : edge K i j ∈ residual K I := by
      rw [mem_residual_iff]
      intro s
      rw [edge_entries]
      exact ite_eq_right (fun v ↦ hij (v.1.trans v.2.symm))
    exact one_ne_zero ((triangle_edge K hij hjk hki).symm.trans (ht he))

end HodgeConjecture.SplitResidualProbes

end
