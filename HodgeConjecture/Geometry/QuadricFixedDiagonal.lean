module

public import HodgeConjecture.Geometry.ProjectiveLineProduct
public import HodgeConjecture.Geometry.ProjectiveLineProper
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# The fixed scheme of ruling exchange

The relative diagonal of the two-chart projective line represents the
fixed points of exchange on all test schemes. Over a field it is a
closed immersion by separatedness.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricFixedDiagonal

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

variable (k : Type u) [CommRing k]

abbrev diagonal : projectiveLine k ⟶ projectiveLineProduct k :=
  pullback.diagonal (projectiveLine k ↘ Spec (.of k))

abbrev exchange : projectiveLineProduct k ≅ projectiveLineProduct k :=
  pullbackSymmetry (projectiveLine k ↘ Spec (.of k)) (projectiveLine k ↘ Spec (.of k))

theorem diagonal_fst : diagonal k ≫ projectiveLineProductFst k = 𝟙 _ :=
  pullback.diagonal_fst _

theorem diagonal_snd : diagonal k ≫ projectiveLineProductSnd k = 𝟙 _ :=
  pullback.diagonal_snd _

theorem diagonal_over :
    diagonal k ≫ projectiveLineProductStructureMorphism k =
      (projectiveLine k ↘ Spec (.of k)) := by
  rw [projectiveLineProductStructureMorphism, ← Category.assoc, diagonal_fst, Category.id_comp]

theorem exchange_fst :
    (exchange k).hom ≫ projectiveLineProductFst k = projectiveLineProductSnd k :=
  pullbackSymmetry_hom_comp_fst _ _

theorem exchange_snd :
    (exchange k).hom ≫ projectiveLineProductSnd k = projectiveLineProductFst k :=
  pullbackSymmetry_hom_comp_snd _ _

theorem exchange_over :
    (exchange k).hom ≫ projectiveLineProductStructureMorphism k =
      projectiveLineProductStructureMorphism k := by
  rw [projectiveLineProductStructureMorphism, ← Category.assoc, exchange_fst]
  exact projectiveLineProductSnd_comp_structureMorphism k

theorem exchange_comp : (exchange k).hom ≫ (exchange k).hom = 𝟙 _ := by
  apply projectiveLineProduct_hom_ext k
  · rw [Category.assoc, exchange_fst, exchange_snd, Category.id_comp]
  · rw [Category.assoc, exchange_snd, exchange_fst, Category.id_comp]

variable {T : Scheme.{u}}

theorem fixed_iff (x : T ⟶ projectiveLineProduct k) :
    x ≫ (exchange k).hom = x ↔ x ≫ projectiveLineProductFst k = x ≫ projectiveLineProductSnd k := by
  constructor
  · intro h
    simpa only [Category.assoc, exchange_snd] using
      congrArg (fun g ↦ g ≫ projectiveLineProductSnd k) h
  · intro h
    apply projectiveLineProduct_hom_ext k
    · rw [Category.assoc, exchange_fst, h]
    · rw [Category.assoc, exchange_snd, h]

theorem diagonal_exchange : diagonal k ≫ (exchange k).hom = diagonal k := by
  rw [fixed_iff, diagonal_fst, diagonal_snd]

/-- The fixed point condition on arbitrary test schemes is represented by the diagonal. -/
theorem fixed_iff_unique (x : T ⟶ projectiveLineProduct k) :
    x ≫ (exchange k).hom = x ↔ ∃! y : T ⟶ projectiveLine k, y ≫ diagonal k = x := by
  constructor
  · intro hx
    refine ⟨x ≫ projectiveLineProductFst k, ?_, ?_⟩
    · apply projectiveLineProduct_hom_ext k
      · rw [Category.assoc, diagonal_fst, Category.comp_id]
      · rw [Category.assoc, diagonal_snd, Category.comp_id]
        exact (fixed_iff k x).mp hx
    · intro y hy
      rw [← hy, Category.assoc, diagonal_fst, Category.comp_id]
  · rintro ⟨y, rfl, _⟩
    rw [Category.assoc, diagonal_exchange]

/-- The equalizer of exchange and identity has the projective line as its vertex. -/
def fixed_isLimit :
    IsLimit (Fork.ofι (f := (exchange k).hom) (g := 𝟙 _) (diagonal k)
      (by rw [Category.comp_id, diagonal_exchange])) := by
  apply Fork.IsLimit.ofExistsUnique
  intro s
  exact (fixed_iff_unique k s.ι).mp (s.condition.trans (Category.comp_id _))

theorem diagonal_closed (K : Type u) [Field K] :
    IsClosedImmersion (diagonal K) := by
  unfold diagonal
  infer_instance

end HodgeConjecture.QuadricFixedDiagonal
