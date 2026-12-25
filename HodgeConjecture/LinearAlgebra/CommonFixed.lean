module

public import HodgeConjecture.LinearAlgebra.SpecializationCoverage
public import Mathlib.Logic.Relation

/-!
# Common fixed functionals and the span of variations

Only the total span of the variations matters for comparison with the
common pullbacks. For rank-one variations, an algebraic class with a
nonzero reading can provide lifts along a chain of nonzero pairings.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.CommonFixed

open LinearMap

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : ι → Module.End K V)

/-- The sum of the images of the variation operators. -/
def variations : Submodule K V := ⨆ i, range (1 - T i)

/-- Common fixed functionals for the dual actions, expressed as kernels. -/
def fixedDual : Submodule K (Module.Dual K V) := ⨅ i, ker (1 - T i).dualMap

theorem mem_fixedDual (φ : Module.Dual K V) :
    φ ∈ fixedDual T ↔ ∀ i, φ.comp (T i) = φ := by
  rw [fixedDual, Submodule.mem_iInf]
  refine forall_congr' fun i ↦ ?_
  rw [mem_ker, LinearMap.ext_iff, LinearMap.ext_iff]
  simp only [dualMap_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub,
    zero_apply, comp_apply, sub_eq_zero]
  exact forall_congr' fun _ ↦ eq_comm

theorem fixedDual_eq : fixedDual T = (variations T).dualAnnihilator := by
  simp only [fixedDual, variations, Submodule.dualAnnihilator_iSup_eq,
    ker_dualMap_eq_dualAnnihilator_range]

variable {B E : Submodule K V}

/-- A common fixed functional vanishing on B must vanish on E precisely
when B and the variations cover E. -/
theorem cover_iff :
    E ≤ B ⊔ variations T ↔ B.dualAnnihilator ⊓ fixedDual T ≤ E.dualAnnihilator := by
  rw [fixedDual_eq, ← Submodule.dualAnnihilator_sup_eq,
    Subspace.dualAnnihilator_le_dualAnnihilator_iff]

variable {F : ι → Type*} [∀ i, AddCommGroup (F i)] [∀ i, Module K (F i)]

/-- Exactness can hold collectively even if a single operator fails to
generate the entire kernel of its specialization. -/
theorem fixedDual_eq_pullbacks_iff (S : ∀ i, V →ₗ[K] F i) :
    fixedDual T = (⨅ i, range (S i).dualMap) ↔
      variations T = ⨆ i, ker (S i) := by
  simp only [fixedDual_eq, range_dualMap_eq_dualAnnihilator_ker,
    ← Submodule.dualAnnihilator_iSup_eq, Subspace.dualAnnihilator_inj]

theorem specialization_cover_iff (S : ∀ i, V →ₗ[K] F i)
    (h : variations T = ⨆ i, ker (S i)) :
    E ≤ B ⊔ ⨆ i, ker (S i) ↔ B.dualAnnihilator ⊓ fixedDual T ≤ E.dualAnnihilator := by
  rw [← h, cover_iff]

section RankOne

variable (δ : ι → V) (ℓ : ι → Module.Dual K V)
    (hT : ∀ i x, T i x = x + ℓ i x • δ i)

include hT

/-- A nonzero reading on a stable subspace puts the corresponding
direction in that subspace. -/
theorem direction_mem (stable : ∀ i, ∀ x ∈ B, T i x ∈ B)
    {i : ι} {x : V} (hx : x ∈ B) (hne : ℓ i x ≠ 0) : δ i ∈ B := by
  have h := B.sub_mem (stable i x hx) hx
  rw [hT, add_sub_cancel_left] at h
  exact (B.smul_mem_iff hne).mp h

/-- Follow directed nonzero pairings. There is no symmetry assumption
on the readings and no finiteness condition on the index set. -/
theorem direction_of_path (stable : ∀ i, ∀ x ∈ B, T i x ∈ B)
    {i j : ι} (hi : δ i ∈ B)
    (path : Relation.ReflTransGen (fun a b ↦ ℓ b (δ a) ≠ 0) i j) : δ j ∈ B := by
  induction path with
  | refl => exact hi
  | tail _ h ih => exact direction_mem T δ ℓ hT stable ih h

theorem variations_le (hd : ∀ i, δ i ∈ B) : variations T ≤ B := by
  refine iSup_le fun i ↦ ?_
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.sub_apply, Module.End.one_apply, hT, sub_add_cancel_left]
  exact B.neg_mem (B.smul_mem _ (hd i))

/-- When every reading is nonzero, common fixed functionals are exactly
those vanishing on the listed directions. -/
theorem fixedDual_eq_span_annihilator (hne : ∀ i, ∃ x, ℓ i x ≠ 0) :
    fixedDual T = (Submodule.span K (Set.range δ)).dualAnnihilator := by
  rw [fixedDual_eq, Subspace.dualAnnihilator_inj]
  refine le_antisymm (variations_le T δ ℓ hT (fun i ↦ Submodule.subset_span ⟨i, rfl⟩))
    (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  obtain ⟨x, hx⟩ := hne i
  have hv : x - T i x ∈ variations T :=
    le_iSup (fun j ↦ range (1 - T j)) i (show x - T i x ∈ range (1 - T i) from ⟨x, rfl⟩)
  rw [hT, sub_add_cancel_left] at hv
  exact ((variations T).smul_mem_iff hx).mp ((variations T).neg_mem_iff.mp hv)

/-- Every direction is reached from some nonzero reading on an already
realized class. The realization need only intertwine the indicated actions. -/
theorem variations_le_range {A : Type*} [AddCommGroup A] [Module K A]
    (cl : A →ₗ[K] V) (P : ι → Module.End K A)
    (square : ∀ i a, cl (P i a) = T i (cl a))
    (reach : ∀ j, ∃ i a, ℓ i (cl a) ≠ 0 ∧
      Relation.ReflTransGen (fun b c ↦ ℓ c (δ b) ≠ 0) i j) :
    variations T ≤ range cl := by
  have stable : ∀ i, ∀ x ∈ range cl, T i x ∈ range cl := by
    rintro i _ ⟨a, rfl⟩
    exact ⟨P i a, square i a⟩
  apply variations_le T δ ℓ hT
  intro j
  obtain ⟨i, a, ha, path⟩ := reach j
  exact direction_of_path T δ ℓ hT stable (direction_mem T δ ℓ hT stable ⟨a, rfl⟩ ha) path

end RankOne

end HodgeConjecture.CommonFixed
