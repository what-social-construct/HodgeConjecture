module

public import HodgeConjecture.Realization.Chow.Examples.SplitResidualProbes
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Tactic.Ring

/-!
# Convolution of sheet differences on finite split schemes

A commutator of two differences recovers the alternating part of an
ordered pair, up to linear terms. Thus local intersection together with
convolution recovers the residual in degree two. For pure convolution,
the unit and words of length at most three already span the entire
Chow correspondence algebra unless the sheet set has size two.

In `edge K i j` the input is i and the output is j.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.SplitResidualProbes

open SplitChowCorrespondence

universe u

variable (K : Type u) [Field K] {I : Type u} [Fintype I] [DecidableEq I]

local notation "n" => (Fintype.card I : ℚ)

/-- Each product is the sum over intermediate sheets, including the two
endpoints. The diagonal correction is present even if the probes coincide. -/
theorem probe_mul_entries (i j s t : I) :
    matrixAlgEquiv K I (probe K i * probe K j) t s =
      (if j = s then 1 else 0) + (if i = t then 1 else 0) -
      (if i = j then 1 else 0) - n * (if j = s ∧ i = t then 1 else 0) := by
  rw [map_mul, Matrix.mul_apply]
  simp only [probe_entries, sub_mul, mul_sub, Finset.sum_sub_distrib]
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  simp [mul_ite, Finset.sum_ite_eq, ite_and]
  split_ifs <;> ring

/-- The commutator of two probes is already off the diagonal. Its
nonlinear term is the alternating point pair, with coefficient −n. -/
theorem probe_commutator (i j : I) :
    probe K i * probe K j - probe K j * probe K i =
      probe K j - probe K i - n • (edge K j i - edge K i j) := by
  apply (matrixAlgEquiv K I).injective
  ext t s
  rw [map_sub, Matrix.sub_apply, probe_mul_entries, probe_mul_entries,
    map_sub, map_sub, map_smul, map_sub, Matrix.sub_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.sub_apply, probe_entries, probe_entries,
    edge_entries, edge_entries, smul_eq_mul]
  simp only [eq_comm (a := i) (b := j)]
  ring

/-- The alternating cubic intersection is recovered by two convolutions
and the linear differences. -/
theorem cubic_from_composition {i j : I} (h : i ≠ j) :
    n • cubic K i j =
      probe K j - probe K i - (probe K i * probe K j - probe K j * probe K i) := by
  rw [cubic_eq K h, probe_commutator, sub_sub_cancel]

omit [DecidableEq I] in
private theorem card_ne_zero_of_sheet (i : I) : n ≠ 0 := by
  let _ : Nonempty I := ⟨i⟩
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- Degree at most two when both operations are allowed. Using
commutators keeps every generator inside the residual. -/
def mixedPairs (I : Type u) [Fintype I] [DecidableEq I] : Set (EndAlgebra K I) :=
  {x | (∃ i, x = probe K i) ∨ (∃ i j, x = quadratic K i j) ∨
       (∃ i j, x = probe K i * probe K j - probe K j * probe K i)}

theorem residual_eq_span_mixed :
    residual K I = Submodule.span ℚ (mixedPairs K I) := by
  let S := Submodule.span ℚ (mixedPairs K I)
  have hp (i : I) : probe K i ∈ S :=
    Submodule.subset_span (show probe K i ∈ mixedPairs K I from Or.inl ⟨i,rfl⟩)
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [residual_eq_span K, Submodule.span_le]
    rintro _ ⟨i,j,h,hq | hc⟩
    · subst_vars
      exact Submodule.subset_span (show quadratic K i j ∈ mixedPairs K I from
        Or.inr (Or.inl ⟨i,j,rfl⟩))
    · subst_vars
      apply (S.smul_mem_iff (card_ne_zero_of_sheet i)).mp
      rw [cubic_from_composition K h]
      refine S.sub_mem (S.sub_mem (hp j) (hp i)) (Submodule.subset_span ?_)
      exact Or.inr (Or.inr ⟨i,j,rfl⟩)
  · rintro _ (⟨i,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩)
    · exact probe_mem_residual K i
    · exact meet_mem_residual K (probe_mem_residual K i) _
    · by_cases h : i = j
      · subst j
        rw [sub_self]
        exact Submodule.zero_mem _
      rw [probe_commutator, ← cubic_eq K h]
      exact (residual K I).sub_mem
        ((residual K I).sub_mem (probe_mem_residual K j) (probe_mem_residual K i))
        ((residual K I).smul_mem _ (meet_mem_residual K
          (meet_mem_residual K (probe_mem_residual K i) _) _))

/-- The fundamental class of the whole pair scheme. Its matrix has
every entry equal to one, unlike the convolution unit. -/
def allPairs (I : Type u) [Fintype I] : EndAlgebra K I :=
  ∑ j, ∑ i, edge K i j

theorem allPairs_entries (s t : I) :
    matrixAlgEquiv K I (allPairs K I) t s = 1 := by
  simp only [allPairs, map_sum, Matrix.sum_apply, edge_entries, ite_and]
  simp

/-- Summing the squares recovers the full pair class unless n = 2. -/
theorem sum_probe_sq :
    ∑ i : I, probe K i * probe K i =
      (2 - n) • allPairs K I - n • (1 : EndAlgebra K I) := by
  apply (matrixAlgEquiv K I).injective
  ext t s
  simp only [map_sum, Matrix.sum_apply, probe_mul_entries, ite_true, map_sub,
    map_smul, map_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    allPairs_entries, Matrix.one_apply, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ite_and]
  simp [eq_comm (a := s) (b := t)]
  ring

theorem allPairs_mul_probe (i s t : I) :
    matrixAlgEquiv K I (allPairs K I * probe K i) t s =
      n * (if i = s then 1 else 0) - 1 := by
  rw [map_mul, Matrix.mul_apply]
  simp [allPairs_entries, probe_entries, Finset.sum_sub_distrib]

theorem probe_mul_allPairs (i : I) :
    probe K i * allPairs K I = n • probe K i - allPairs K I * probe K i := by
  apply (matrixAlgEquiv K I).injective
  ext t s
  rw [map_sub, map_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    allPairs_mul_probe, map_mul, Matrix.mul_apply]
  simp only [allPairs_entries, probe_entries, mul_one, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

/-- Recover a point (including a diagonal point) from products with
the full pair class and the length-two words. -/
theorem edge_from_convolution (i j : I) :
    (n * n) • edge K i j =
      allPairs K I * probe K i - probe K j * allPairs K I +
        (2 - n * (if j = i then 1 else 0)) • allPairs K I -
        n • (probe K j * probe K i) := by
  apply (matrixAlgEquiv K I).injective
  ext t s
  rw [probe_mul_allPairs]
  simp only [map_smul, map_sub, map_add, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.add_apply, smul_eq_mul, edge_entries, allPairs_mul_probe,
    probe_entries, allPairs_entries, probe_mul_entries]
  ring

/-- Linear images of the full pair class can be computed with just the
unit and the squares. The statement also applies to left or right
multiplication by one further probe. -/
theorem image_allPairs_mem (h : Fintype.card I ≠ 2)
    (S : Submodule ℚ (EndAlgebra K I)) (f : Module.End ℚ (EndAlgebra K I))
    (h₀ : f 1 ∈ S) (h₂ : ∀ i : I, f (probe K i * probe K i) ∈ S) :
    f (allPairs K I) ∈ S := by
  have hn : (2 : ℚ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)
  apply (S.smul_mem_iff hn).mp
  rw [← map_smul, ← sub_add_cancel ((2 - n) • allPairs K I) (n • 1),
    ← sum_probe_sq K, map_add, map_sum, map_smul]
  exact S.add_mem (S.sum_mem fun i _ ↦ h₂ i) (S.smul_mem _ h₀)

/-- A rational subspace containing the unit, the probes, their products,
and the triples dᵢ² dⱼ is the whole algebra.
There is no nonemptiness hypothesis. -/
theorem eq_top_of_short_words (h : Fintype.card I ≠ 2)
    (S : Submodule ℚ (EndAlgebra K I)) (h₀ : (1 : EndAlgebra K I) ∈ S)
    (h₁ : ∀ i : I, probe K i ∈ S)
    (h₂ : ∀ i j : I, probe K i * probe K j ∈ S)
    (hr : ∀ i j : I, (probe K i * probe K i) * probe K j ∈ S) :
    S = ⊤ := by
  have ha : allPairs K I ∈ S :=
    image_allPairs_mem K h S LinearMap.id h₀ fun i ↦ h₂ i i
  have he (i j : I) : edge K i j ∈ S := by
    have hright (s : I) : allPairs K I * probe K s ∈ S :=
      image_allPairs_mem K h S (LinearMap.mulRight ℚ (probe K s))
        (by simpa using h₁ s) (fun k ↦ hr k s)
    have hleft : probe K j * allPairs K I ∈ S := by
      rw [probe_mul_allPairs]
      exact S.sub_mem (S.smul_mem _ (h₁ j)) (hright j)
    have hn := card_ne_zero_of_sheet i
    apply (S.smul_mem_iff (mul_ne_zero hn hn)).mp
    rw [edge_from_convolution K i j]
    exact S.sub_mem (S.add_mem (S.sub_mem (hright i) hleft) (S.smul_mem _ ha))
      (S.smul_mem _ (h₂ j i))
  apply Submodule.eq_top_iff'.mpr
  intro x
  rw [expand_edges K x]
  exact S.sum_mem fun j _ ↦ S.sum_mem fun i _ ↦ S.smul_mem _ (he i j)

/-- Except on two sheets the individual differences generate the
unital rational Chow algebra by convolution alone. -/
theorem adjoin_probes_eq_top (h : Fintype.card I ≠ 2) :
    Algebra.adjoin ℚ (Set.range (probe K (I := I))) = ⊤ := by
  let A := Algebra.adjoin ℚ (Set.range (probe K (I := I)))
  have hp (i : I) : probe K i ∈ A := Algebra.subset_adjoin ⟨i,rfl⟩
  have ht : A.toSubmodule = ⊤ :=
    eq_top_of_short_words K h A.toSubmodule A.one_mem hp
      (fun i j ↦ A.mul_mem (hp i) (hp j))
      (fun i j ↦ A.mul_mem (A.mul_mem (hp i) (hp i)) (hp j))
  exact top_unique fun x _ ↦ (Submodule.eq_top_iff'.mp ht x : x ∈ A.toSubmodule)

end HodgeConjecture.SplitResidualProbes

end
