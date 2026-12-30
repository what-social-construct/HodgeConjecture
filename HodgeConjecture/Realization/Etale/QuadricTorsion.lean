module

public import HodgeConjecture.Geometry.QuadricFixedDiagonal
public import HodgeConjecture.Geometry.ProjectiveLineProductSections
public import HodgeConjecture.Realization.Etale.TateCohomology
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel

/-!
# Two ruling pullbacks at finite étale levels

The two zero sections recover both coordinates if the point group vanishes.
A cardinality bound then implies generation. Reconstruction of the signed
part only needs generation, since constants cancel on the two projections.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricTorsion

open AlgebraicGeometry CategoryTheory EtaleTate

variable (ℓ n : ℕ) [Fact ℓ.Prime]

local notation "L" => EtaleAdic.Tower.obj (tower ℓ 2 (projectiveLine ℂ)) n
local notation "Q" => EtaleAdic.Tower.obj (tower ℓ 2 (projectiveLineProduct ℂ)) n
local notation "P" => EtaleAdic.Tower.obj (tower ℓ 2 (Spec (CommRingCat.of ℂ))) n
local notation "p₁" => projectiveLineProductFst ℂ
local notation "p₂" => projectiveLineProductSnd ℂ
local notation "s₁" => projectiveLineProductZeroSecond ℂ
local notation "s₂" => projectiveLineProductZeroFirst ℂ
local notation "d" => QuadricFixedDiagonal.diagonal ℂ
local notation "c" => (projectiveLine ℂ ↘ Spec (CommRingCat.of ℂ)) ≫ projectiveLineZeroSection ℂ

/-- Every class at this level is a sum of pullbacks from the two lines. -/
def Generated : Prop :=
  ∀ z : Q, ∃ a b : L, z = stage ℓ 2 p₁ n a + stage ℓ 2 p₂ n b

private theorem stage_stage {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : (tower ℓ 2 Z).obj n) :
    stage ℓ 2 f n (stage ℓ 2 g n x) = stage ℓ 2 (f ≫ g) n x := by
  rw [stage_comp]
  rfl

private theorem constant_zero [Subsingleton P] (x : L) :
    stage ℓ 2 c n x = 0 := by
  rw [← stage_stage, Subsingleton.elim (stage ℓ 2 (projectiveLineZeroSection ℂ) n x) 0,
    map_zero]

theorem sections_leftInverse [Subsingleton P] :
    Function.LeftInverse (fun z : Q ↦ (stage ℓ 2 s₁ n z, stage ℓ 2 s₂ n z))
      (fun x : L × L ↦ stage ℓ 2 p₁ n x.1 + stage ℓ 2 p₂ n x.2) := by
  rintro ⟨a, b⟩
  apply Prod.ext
  · change stage ℓ 2 s₁ n (stage ℓ 2 p₁ n a + stage ℓ 2 p₂ n b) = a
    rw [map_add, stage_stage, stage_stage, projectiveLineProductZeroSecond_fst,
      projectiveLineProductZeroSecond_snd, stage_id, constant_zero, add_zero]
    rfl
  · change stage ℓ 2 s₂ n (stage ℓ 2 p₁ n a + stage ℓ 2 p₂ n b) = b
    rw [map_add, stage_stage, stage_stage, projectiveLineProductZeroFirst_fst,
      projectiveLineProductZeroFirst_snd, stage_id, constant_zero, zero_add]
    rfl

theorem generated_of_card [Subsingleton P] [Finite Q]
    (h : Nat.card Q ≤ Nat.card L ^ 2) : Generated ℓ n := by
  have hc : Nat.card Q ≤ Nat.card (L × L) := by
    rw [Nat.card_prod, ← sq]
    exact h
  have hs := ((sections_leftInverse ℓ n).injective.bijective_of_nat_card_le hc).surjective
  intro z
  obtain ⟨⟨a, b⟩, hz⟩ := hs z
  exact ⟨a, b, hz.symm⟩

private theorem constant_pullbacks (x : L) :
    stage ℓ 2 p₂ n (stage ℓ 2 c n x) = stage ℓ 2 p₁ n (stage ℓ 2 c n x) := by
  rw [stage_stage, stage_stage, ← Category.assoc, ← Category.assoc,
    projectiveLineProductSnd_comp_structureMorphism,
    projectiveLineProductFst_comp_structureMorphism]

/-- The same reconstruction at every level uses only the diagonal and one
fixed section, so its coordinates are automatically compatible in the tower. -/
theorem reconstruct (h : Generated ℓ n) (z : Q) :
    z = stage ℓ 2 p₁ n (stage ℓ 2 d n z) +
      (stage ℓ 2 p₂ n (stage ℓ 2 s₂ n z) - stage ℓ 2 p₁ n (stage ℓ 2 s₂ n z)) := by
  obtain ⟨a, b, rfl⟩ := h z
  have hd : stage ℓ 2 d n (stage ℓ 2 p₁ n a + stage ℓ 2 p₂ n b) = a + b := by
    rw [map_add, stage_stage, stage_stage, QuadricFixedDiagonal.diagonal_fst,
      QuadricFixedDiagonal.diagonal_snd, stage_id]
    rfl
  have hs : stage ℓ 2 s₂ n (stage ℓ 2 p₁ n a + stage ℓ 2 p₂ n b) = stage ℓ 2 c n a + b := by
    rw [map_add, stage_stage, stage_stage, projectiveLineProductZeroFirst_fst,
      projectiveLineProductZeroFirst_snd, stage_id]
    rfl
  rw [hd, hs, map_add, map_add, map_add, constant_pullbacks]
  abel

end HodgeConjecture.QuadricTorsion
