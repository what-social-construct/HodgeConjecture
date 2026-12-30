module

public import HodgeConjecture.Realization.Etale.AdicGenerator
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Recognizing a nonzero rational class by its finite orders

A compatible family whose nth entry has order ℓ^n has trivial annihilator
in ℤ_[ℓ]. Its image survives extension of scalars to ℚ_[ℓ], independently
of whether the finite groups are cyclic. With a matching upper bound on
their orders, the family also gives normalized coordinates.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleAdic.Tower

open TensorProduct

attribute [local instance] residueModule stageModule

variable {ℓ : ℕ} [Fact ℓ.Prime] {A : Tower ℓ}
    (x : A.limit) (h : ∀ n (k : ℕ), k • x.val n = 0 ↔ ℓ ^ n ∣ k)

/-- Multiples of the chosen class at one level. -/
def multiples (n : ℕ) : ZMod (ℓ ^ n) →+ A.obj n where
  toFun k := k • x.val n
  map_zero' := zero_smul _ _
  map_add' a b := add_smul a b (x.val n)

theorem multiples_apply (n : ℕ) (k : ZMod (ℓ ^ n)) :
    multiples x n k = k.val • x.val n := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ n)), ZMod.natCast_zmod_val]
  rfl

include h in
theorem multiples_injective (n : ℕ) : Function.Injective (multiples x n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro k hk
  rw [multiples_apply, h] at hk
  exact k.natCast_zmod_val.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hk)

include h in
theorem smul_eq_zero_of_order {r : ℤ_[ℓ]} (hr : r • x = 0) : r = 0 := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  apply multiples_injective x h n
  rw [map_zero, map_zero]
  exact congrArg (fun y : A.limit ↦ y.val n) hr

include h in
theorem one_tmul_ne_zero : (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] x ≠ 0 := by
  intro hx
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ_[ℓ])
    (TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] A.limit 1) (m := x)).mp hx
  exact (mem_nonZeroDivisors_iff_ne_zero.mp s.property)
    (smul_eq_zero_of_order x h (r := s.val) hs)

variable (bound : ∀ n, Finite (A.obj n) ∧ Nat.card (A.obj n) ≤ ℓ ^ n)

/-- A matching order bound makes the multiples exhaustive. -/
def multiplesEquiv (n : ℕ) : ZMod (ℓ ^ n) ≃+ A.obj n := by
  have := (bound n).1
  apply AddEquiv.ofBijective (multiples x n)
  apply (multiples_injective x h n).bijective_of_nat_card_le
  have hc : Nat.card (ZMod (ℓ ^ n)) = ℓ ^ n := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  exact (bound n).2.trans hc.ge

/-- Coordinate one is the chosen class at every level. -/
def coordinatesOfOrder : Coordinates A where
  coord n := (multiplesEquiv x h bound n).symm
  comm n y := by
    obtain ⟨k, rfl⟩ := (multiplesEquiv x h bound (n + 1)).surjective y
    rw [AddEquiv.symm_apply_apply]
    apply (multiplesEquiv x h bound n).injective
    rw [AddEquiv.apply_symm_apply]
    change A.step n (multiples x (n + 1) k) = multiples x n (ZMod.cast k)
    rw [multiples_apply, map_nsmul, x.property, ZMod.cast_eq_val]
    change _ = (_ : ZMod (ℓ ^ n)) • x.val n
    rw [Nat.cast_smul_eq_nsmul]

theorem coordinatesOfOrder_apply (n : ℕ) :
    (coordinatesOfOrder x h bound).coord n (x.val n) = 1 := by
  apply (multiplesEquiv x h bound n).injective
  change multiplesEquiv x h bound n ((multiplesEquiv x h bound n).symm (x.val n)) = _
  rw [AddEquiv.apply_symm_apply]
  exact (one_smul (ZMod (ℓ ^ n)) (x.val n)).symm

/-- A family of coordinate-one entries gives the normalized rational generator. -/
theorem Coordinates.rationalEquiv_symm_one (c : Coordinates A) (y : A.limit)
    (hy : ∀ n, c.coord n (y.val n) = 1) :
    c.rationalEquiv.symm 1 = (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] y := by
  have hu : c.integralEquiv y = 1 := by
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    rw [c.integralEquiv_mod, hy, map_one]
  apply c.rationalEquiv.injective
  rw [LinearEquiv.apply_symm_apply, c.rationalEquiv_tmul, hu, one_mul]
  rfl

end HodgeConjecture.EtaleAdic.Tower
