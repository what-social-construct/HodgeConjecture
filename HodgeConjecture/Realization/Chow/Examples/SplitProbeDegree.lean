module

public import HodgeConjecture.Realization.Chow.Examples.SplitResidualProbes
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Obstructions to generation by short convolution words

The sum of a row and the corresponding column is independent of the label
for every convolution word of length at most two in the sheet differences.
This excludes diagonal points on two or more sheets and directed edges on
three or more. On two sheets the probes are negatives of one another, so
even the full unital algebra they generate is proper.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.SplitResidualProbes

open SplitChowCorrespondence

universe u

variable (K : Type u) [Field K] (I : Type u) [Fintype I] [DecidableEq I]

/-- Convolution words of length at most two, including the empty word. -/
def wordsTwo : Set (EndAlgebra K I) :=
  {x | x = 1 ∨ (∃ s : I, x = probe K s) ∨ (∃ s t : I, x = probe K s * probe K t)}

variable {I}

/-- Total input and output coefficients at one label, counting loops twice. -/
def incidence (i : I) : EndAlgebra K I →ₗ[ℚ] ℚ where
  toFun x := (∑ j, matrixAlgEquiv K I x i j) + ∑ j, matrixAlgEquiv K I x j i
  map_add' x y := by
    simp only [map_add, Matrix.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    simp only [map_smul, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum,
      mul_add]

theorem incidence_apply (i : I) (x : EndAlgebra K I) :
    incidence K i x =
      (∑ j, matrixAlgEquiv K I x i j) + ∑ j, matrixAlgEquiv K I x j i := rfl

theorem incidence_edge (s t i : I) :
    incidence K i (edge K s t) =
      (if t = i then 1 else 0) + (if s = i then 1 else 0) := by
  simp only [incidence_apply, edge_entries]
  by_cases ht : t = i <;> by_cases hs : s = i <;> simp [ht, hs]

private theorem row_probe (s i : I) :
    ∑ j, matrixAlgEquiv K I (probe K s) i j =
      1 - (Fintype.card I : ℚ) * (if s = i then 1 else 0) := by
  simp [probe_entries, Finset.sum_sub_distrib]

private theorem row_product (s t i : I) :
    ∑ j, matrixAlgEquiv K I (probe K s * probe K t) i j =
      1 - (Fintype.card I : ℚ) * (if s = t then 1 else 0) := by
  simp only [map_mul, Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, row_probe, mul_sub, mul_one, Finset.sum_sub_distrib, ← mul_assoc]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    probe_entries]
  split_ifs <;> ring

theorem incidence_probe (s i : I) : incidence K i (probe K s) = 0 := by
  simp only [incidence_apply, probe_entries, Finset.sum_sub_distrib]
  ring

theorem incidence_product (s t i : I) :
    incidence K i (probe K s * probe K t) =
      2 * (1 - (Fintype.card I : ℚ) * (if s = t then 1 else 0)) := by
  have h (j : I) : matrixAlgEquiv K I (probe K s * probe K t) j i =
      matrixAlgEquiv K I (probe K t * probe K s) i j := by
    simp only [map_mul, Matrix.mul_apply, probe_entries]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp only [incidence_apply, h, row_product, eq_comm (a := t) (b := s), two_mul]

theorem incidence_eq_of_mem_wordsTwo {x : EndAlgebra K I}
    (hx : x ∈ Submodule.span ℚ (wordsTwo K I)) (i j : I) :
    incidence K i x = incidence K j x := by
  have h : Submodule.span ℚ (wordsTwo K I) ≤ LinearMap.ker (incidence K i - incidence K j) := by
    refine Submodule.span_le.mpr ?_
    intro y hy
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    rcases hy with rfl | ⟨s,rfl⟩ | ⟨s,t,rfl⟩
    · simp only [incidence_apply, map_one, Matrix.one_apply]
      simp
    · rw [incidence_probe, incidence_probe]
    · rw [incidence_product, incidence_product]
  exact sub_eq_zero.mp (show incidence K i x - incidence K j x = 0 from h hx)

theorem wordsTwo_lt_top {i j : I} (hij : i ≠ j) :
    Submodule.span ℚ (wordsTwo K I) < ⊤ := by
  refine lt_of_le_not_ge le_top fun h ↦ ?_
  have he : edge K i i ∈ Submodule.span ℚ (wordsTwo K I) := h Submodule.mem_top
  have hc := incidence_eq_of_mem_wordsTwo K he i j
  norm_num [incidence_edge, hij] at hc

/-- With a third sheet, even the residual space contains a point missed by
all linear combinations of the first two convolution degrees. -/
theorem residual_not_le_wordsTwo {i j k : I} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    ¬ residual K I ≤ Submodule.span ℚ (wordsTwo K I) := by
  intro h
  have he : edge K i j ∈ residual K I := by
    rw [mem_residual_iff]
    intro s
    rw [edge_entries]
    exact ite_eq_right fun v ↦ hij (v.1.trans v.2.symm)
  have hc := incidence_eq_of_mem_wordsTwo K (h he) i k
  simp [incidence_edge, hij.symm, hjk, hki.symm] at hc

/-- On two sheets either probe squares to minus the identity under convolution. -/
theorem probe_square_pair {i j : I} (hij : i ≠ j) (hI : Finset.univ = ({i,j} : Finset I)) :
    probe K i * probe K i = -1 := by
  have hp (s : I) : s = i ∨ s = j := by
    simpa only [hI, Finset.mem_insert, Finset.mem_singleton] using Finset.mem_univ s
  apply (matrixAlgEquiv K I).injective
  ext s t
  rw [map_mul, map_neg, map_one, Matrix.mul_apply, hI, Finset.sum_pair hij]
  rcases hp s with hs | hs <;> subst s <;> rcases hp t with ht | ht <;> subst t <;>
    simp only [probe_entries, Matrix.neg_apply, Matrix.one_apply] <;> simp [hij, hij.symm]

/-- Exact two-sheet description of the unital algebra of differences. -/
theorem mem_adjoin_probes_pair_iff {i j : I} (hij : i ≠ j)
    (hI : Finset.univ = ({i,j} : Finset I)) (x : EndAlgebra K I) :
    x ∈ Algebra.adjoin ℚ (Set.range (probe K (I := I))) ↔
      ∃ a b : ℚ, x = a • (1 : EndAlgebra K I) + b • probe K i := by
  have hp (s : I) : s = i ∨ s = j := by
    simpa only [hI, Finset.mem_insert, Finset.mem_singleton] using Finset.mem_univ s
  have hn : probe K j = -probe K i := by
    apply (matrixAlgEquiv K I).injective
    ext s t
    rcases hp s with hs | hs <;> subst s <;> rcases hp t with ht | ht <;> subst t <;>
      simp only [map_neg, Matrix.neg_apply, probe_entries] <;> simp [hij, hij.symm]
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨s,rfl⟩ := hx
      rcases hp s with rfl | rfl
      · exact ⟨0, 1, by simp⟩
      · exact ⟨0, -1, by simp [hn]⟩
    | algebraMap r => exact ⟨r, 0, by simp [Algebra.algebraMap_eq_smul_one]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,b,rfl⟩ := hx
      obtain ⟨c,d,rfl⟩ := hy
      exact ⟨a+c, b+d, by module⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a,b,rfl⟩ := hx
      obtain ⟨c,d,rfl⟩ := hy
      refine ⟨a*c-b*d, a*d+b*c, ?_⟩
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        probe_square_pair K hij hI]
      module
  · rintro ⟨a,b,rfl⟩
    exact add_mem (Subalgebra.smul_mem _ (one_mem _) _)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) _)

/-- On two sheets no convolution word of any degree removes the obstruction. -/
theorem adjoin_probes_lt_top_of_card_two (hI : Fintype.card I = 2) :
    Algebra.adjoin ℚ (Set.range (probe K (I := I))) < ⊤ := by
  obtain ⟨i, j, hij, hp⟩ := Finset.card_eq_two.mp (show (Finset.univ : Finset I).card = 2 from hI)
  refine lt_of_le_not_ge le_top fun h ↦ (wordsTwo_lt_top K hij).not_ge ?_
  intro x _
  obtain ⟨a,b,rfl⟩ := (mem_adjoin_probes_pair_iff K hij hp x).mp (h Algebra.mem_top)
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inl ⟨i,rfl⟩))))

end HodgeConjecture.SplitResidualProbes

end
