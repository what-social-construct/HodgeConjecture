module

public import HodgeConjecture.Realization.Etale.QuadricDiagonal
public import HodgeConjecture.Realization.Etale.QuadricTorsion
public import HodgeConjecture.Realization.Etale.PointVanishing
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Recovering the étale diagonal kernel from finite levels

A zero section detects every signed ruling difference. If the two
projections generate at every torsion level, one and the same section
recovers the second coordinate throughout the tower.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricEtale

open AlgebraicGeometry CategoryTheory EtaleTate QuadricFixedDiagonal

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "p₁" => projectiveLineProductFst ℂ
local notation "p₂" => projectiveLineProductSnd ℂ
local notation "d" => QuadricFixedDiagonal.diagonal ℂ
local notation "s" => projectiveLineProductZeroFirst ℂ

theorem point (n : ℕ) : Subsingleton ((tower ℓ 2 (Spec (.of ℂ))).obj n) :=
  EtaleCohomology.point_subsingleton ℂ (mu ℓ n) 1

theorem zero_pull : pull ℓ 2 (projectiveLineZeroSection ℂ) = 0 := by
  have h : integralPull ℓ 2 (projectiveLineZeroSection ℂ) = 0 := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    funext n
    exact (point ℓ n).elim _ _
  rw [pull, h, LinearMap.baseChange_zero]

/-- Restrict to the section with first coordinate zero. -/
def probe : Surface ℓ →ₗ[ℚ_[ℓ]] Line ℓ := pull ℓ 2 s

@[simp]
theorem probe_first (a : Line ℓ) : probe ℓ (first ℓ a) = 0 := by
  rw [probe, first, pull_pull, projectiveLineProductZeroFirst_fst,
    pull_comp, zero_pull, LinearMap.comp_apply, LinearMap.zero_apply, map_zero]

@[simp]
theorem probe_second (a : Line ℓ) : probe ℓ (second ℓ a) = a := by
  rw [probe, second, pull_pull, projectiveLineProductZeroFirst_snd,
    pull_id, LinearMap.id_apply]

@[simp]
theorem probe_signed (a : Line ℓ) : probe ℓ (aVanishingCycle ℓ a) = a := by
  rw [aVanishingCycle, LinearMap.sub_apply, map_sub, probe_second, probe_first, sub_zero]

theorem signed_injective : Function.Injective (aVanishingCycle ℓ) :=
  Function.LeftInverse.injective (g := probe ℓ) (probe_signed ℓ)

theorem signed_ne_zero {a : Line ℓ} (ha : a ≠ 0) : aVanishingCycle ℓ a ≠ 0 :=
  (map_ne_zero_iff _ (signed_injective ℓ)).mpr ha

/-- One finite cardinal bound at each level suffices. -/
def SizeBound : Prop :=
  ∀ n, Finite ((tower ℓ 2 (projectiveLineProduct ℂ)).obj n) ∧
    Nat.card ((tower ℓ 2 (projectiveLineProduct ℂ)).obj n) ≤
      Nat.card ((tower ℓ 2 (projectiveLine ℂ)).obj n) ^ 2

theorem generated_of_bound (h : SizeBound ℓ) (n : ℕ) : QuadricTorsion.Generated ℓ n := by
  have := point ℓ n
  have := (h n).1
  exact QuadricTorsion.generated_of_card ℓ n (h n).2

/-- The same reconstruction at every level yields an equality of maps
on compatible families, without any inverse-limit exactness hypothesis. -/
theorem integral_reconstruct (h : ∀ n, QuadricTorsion.Generated ℓ n) :
    LinearMap.id =
      (integralPull ℓ 2 p₁).comp (integralPull ℓ 2 d) +
      ((integralPull ℓ 2 p₂).comp (integralPull ℓ 2 s) -
        (integralPull ℓ 2 p₁).comp (integralPull ℓ 2 s)) := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  funext n
  exact QuadricTorsion.reconstruct ℓ n (h n) (z.val n)

theorem reconstruct (h : ∀ n, QuadricTorsion.Generated ℓ n) (z : Surface ℓ) :
    z = first ℓ (restrict ℓ z) + aVanishingCycle ℓ (probe ℓ z) := by
  have he := congrArg (LinearMap.baseChange ℚ_[ℓ]) (integral_reconstruct ℓ h)
  rw [LinearMap.baseChange_id, LinearMap.baseChange_add, LinearMap.baseChange_sub,
    LinearMap.baseChange_comp, LinearMap.baseChange_comp, LinearMap.baseChange_comp] at he
  exact LinearMap.congr_fun he z

theorem kernel_of_generated (h : ∀ n, QuadricTorsion.Generated ℓ n) :
    LinearMap.ker (restrict ℓ) = LinearMap.range (aVanishingCycle ℓ) := by
  apply le_antisymm _ ((signed_le_image ℓ).trans (image_le_kernel ℓ))
  intro z hz
  have he := reconstruct ℓ h z
  rw [LinearMap.mem_ker.mp hz, map_zero, zero_add] at he
  exact ⟨_, he.symm⟩

theorem fixed_diagonal_of_bound (h : SizeBound ℓ) :
    LinearMap.range (swap ℓ - 1) = LinearMap.ker (restrict ℓ) ∧
    LinearMap.ker (restrict ℓ) = LinearMap.range (aVanishingCycle ℓ) := by
  have he := kernel_of_generated ℓ (generated_of_bound ℓ h)
  exact ⟨le_antisymm (image_le_kernel ℓ) (he.symm ▸ signed_le_image ℓ), he⟩

end HodgeConjecture.QuadricEtale
