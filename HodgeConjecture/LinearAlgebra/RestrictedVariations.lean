module

public import HodgeConjecture.LinearAlgebra.CommonFixed
public import HodgeConjecture.LinearAlgebra.ResidualTransport
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective

/-!
# Generators for the intersection of variations with a prescribed kernel

For a reading w on V, choose a single linear lift r of the readings
from D, with values in D. Subtracting r ∘ w from the identity sends
any generating set of D onto a generating set of D ∩ ker w. In
particular the original generators may all lie outside ker w.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.RestrictedVariations

open CommonFixed LinearMap

variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {A B D E : Submodule K V}

/-- Only the known subspace B needs to have the prescribed type. -/
theorem le_iff_of_cover (hc : E ≤ B ⊔ D) (hb : B ≤ A) (ht : B ≤ E) :
    E ≤ A ↔ D ⊓ E ≤ A := by
  have he := (ResidualTransport.cover_iff_eq_sup_inf ht).mp hc
  exact ⟨fun h ↦ inf_le_right.trans h, fun h ↦ he.le.trans (sup_le hb h)⟩

theorem le_iff_of_fixed (T : ι → Module.End K V) (hb : B ≤ A) (ht : B ≤ E)
    (detect : B.dualAnnihilator ⊓ fixedDual T ≤ E.dualAnnihilator) :
    E ≤ A ↔ variations T ⊓ E ≤ A :=
  le_iff_of_cover ((cover_iff T).mpr detect) hb ht

/-- Testing the intersection on the dual allows a functional vanishing
on E as well as a common fixed functional. -/
theorem le_iff_dual (T : ι → Module.End K V) :
    variations T ⊓ E ≤ A ↔ A.dualAnnihilator ≤ fixedDual T ⊔ E.dualAnnihilator := by
  rw [← Subspace.dualAnnihilator_le_dualAnnihilator_iff,
    Subspace.dualAnnihilator_inf_eq, fixedDual_eq]

variable (w : V →ₗ[K] W) (r : W →ₗ[K] V)

/-- A partial section is required only over the readings that occur on D. -/
def SectionOn (D : Submodule K V) : Prop :=
  ∀ x ∈ D, r (w x) ∈ D ∧ w (r (w x)) = w x

/-- Choose a section of the restriction to its image, then extend it.
This choice involves no algebraic subspace A. -/
theorem exists_section (D : Submodule K V) : ∃ r, SectionOn w r D := by
  let f := w.domRestrict D
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g, hg⟩ := s.exists_extend
  refine ⟨D.subtype.comp g, fun x hx ↦ ⟨(g (w x)).property, ?_⟩⟩
  let y : D := ⟨x, hx⟩
  have h : g (w x) = s (f.rangeRestrict y) := LinearMap.congr_fun hg (f.rangeRestrict y)
  change w ((g (w x) : D) : V) = w x
  rw [h]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict y))

/-- The same linear correction is used for all generators. -/
def correct : Module.End K V := LinearMap.id - r.comp w

theorem correct_apply (x : V) : correct w r x = x - r (w x) := rfl

theorem correct_of_mem_ker {x : V} (hx : x ∈ ker w) : correct w r x = x := by
  rw [correct_apply, mem_ker.mp hx, map_zero, sub_zero]

/-- The corrected image is exact and independent of the section. -/
theorem map_correct (hr : SectionOn w r D) : D.map (correct w r) = D ⊓ ker w := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hd, he⟩ := hr x hx
    rw [correct_apply]
    exact ⟨D.sub_mem hx hd, mem_ker.mpr (by rw [map_sub, he, sub_self])⟩
  · exact fun x hx ↦ ⟨x, hx.1, correct_of_mem_ker w r hx.2⟩

/-- The obstruction on D depends only on the reading iff it vanishes
on all combinations with zero reading. -/
theorem le_iff_factor :
    D ⊓ ker w ≤ A ↔ ∃ g : W →ₗ[K] V ⧸ A, ∀ x ∈ D, A.mkQ x = g (w x) := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := exists_section w D
    refine ⟨A.mkQ.comp s, fun x hx ↦ sub_eq_zero.mp ?_⟩
    rw [comp_apply, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact h ((map_correct w s hs).le ⟨x, hx, rfl⟩)
  · rintro ⟨g, hg⟩ x ⟨hx, he⟩
    apply (Submodule.Quotient.mk_eq_zero A).mp
    change A.mkQ x = 0
    rw [hg x hx, mem_ker.mp he, map_zero]

/-- In the rank-one case it suffices to lift the corrected directions.
A nonzero reading for each operator ensures its direction occurs. -/
theorem le_iff_directions (T : ι → Module.End K V) (δ : ι → V)
    (ℓ : ι → Module.Dual K V) (hT : ∀ i x, T i x = x + ℓ i x • δ i)
    (hne : ∀ i, ∃ x, ℓ i x ≠ 0) (hr : SectionOn w r (variations T)) :
    variations T ⊓ ker w ≤ A ↔ ∀ i, correct w r (δ i) ∈ A := by
  have hd := fixedDual_eq_span_annihilator T δ ℓ hT hne
  rw [fixedDual_eq, Subspace.dualAnnihilator_inj] at hd
  rw [← map_correct w r hr, hd, Submodule.map_le_iff_le_comap, Submodule.span_le]
  exact ⟨fun h i ↦ h ⟨i, rfl⟩, by rintro h _ ⟨i, rfl⟩; exact h i⟩

end HodgeConjecture.RestrictedVariations
