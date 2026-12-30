module

public import HodgeConjecture.Realization.Etale.QuadricCollision
public import Mathlib.RingTheory.Localization.BaseChange

/-!
# Clearing denominators while preserving finitely many restriction equations

A rational class in the common kernel of a finite family of pullbacks has a
nonzero multiple represented by an integral class in the same common kernel.
After lifting the class, we kill the possible torsion in its restrictions
with a single additional denominator.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleRuling

open AlgebraicGeometry CategoryTheory EtaleTate QuadricEtale
open scoped TensorProduct

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Simultaneous denominator clearing for a finite family of pullbacks.
The integral cohomology of the sources may have torsion. -/
theorem clear_pull_denominators (d : ℕ) {Y : Scheme.{0}} {I : Type} [Fintype I]
    (f : I → Σ X : Scheme.{0}, X ⟶ Y)
    (x : rational ℓ d Y) (hx : ∀ i, pull ℓ d (f i).2 x = 0) :
    ∃ (r : ℚ_[ℓ]) (y : integral ℓ d Y), r ≠ 0 ∧
      r • x = (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] y ∧ ∀ i, integralPull ℓ d (f i).2 y = 0 := by
  obtain ⟨⟨z, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ_[ℓ])
    (TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] (integral ℓ d Y) 1) x
  change s.val • x = (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] z at hs
  have hz (i : I) : ∃ t : nonZeroDivisors ℤ_[ℓ], t.val • integralPull ℓ d (f i).2 z = 0 := by
    apply (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ_[ℓ])
      (TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] (integral ℓ d (f i).1) 1)
      (m := integralPull ℓ d (f i).2 z)).mp
    change pull ℓ d (f i).2 ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] z) = 0
    rw [← hs, ← algebraMap_smul ℚ_[ℓ], map_smul, hx, smul_zero]
  choose t ht using hz
  let a := ∏ i, t i
  refine ⟨algebraMap ℤ_[ℓ] ℚ_[ℓ] (a * s).val, a.val • z,
    (IsLocalization.map_units ℚ_[ℓ] (a * s)).ne_zero, ?_, ?_⟩
  · rw [algebraMap_smul, Submonoid.coe_mul, mul_smul, hs]
    exact (map_smul (TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] (integral ℓ d Y) 1) a.val z).symm
  · intro i
    obtain ⟨u, hu⟩ := show t i ∣ a from Finset.dvd_prod_of_mem t (Finset.mem_univ i)
    rw [map_smul, hu, Submonoid.coe_mul, mul_comm, mul_smul, ht, smul_zero]

/-- The diagonal and all four affine chart equations can be imposed together
on the integral representative of a nonzero scalar multiple. -/
theorem clear_chart_denominators (x : Surface ℓ) (hd : restrict ℓ x = 0)
    (hc : ∀ i j, pull ℓ 2 (corner i j) x = 0) :
    ∃ (r : ℚ_[ℓ]) (y : integral ℓ 2 quadric), r ≠ 0 ∧
      r • x = (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] y ∧ integralPull ℓ 2 Δ y = 0 ∧
      ∀ i j, integralPull ℓ 2 (corner i j) y = 0 := by
  let f : Option (Bool × Bool) → Σ X : Scheme.{0}, X ⟶ quadric
    | none => ⟨_, Δ⟩
    | some (i, j) => ⟨_, corner i j⟩
  have h : ∀ k, pull ℓ 2 (f k).2 x = 0 := by
    rintro (_ | ⟨i, j⟩)
    · exact hd
    · exact hc i j
  obtain ⟨r, y, hr, hy, hp⟩ := clear_pull_denominators ℓ 2 f x h
  exact ⟨r, y, hr, hy, hp none, fun i j ↦ hp (some (i, j))⟩

end HodgeConjecture.EtaleRuling
