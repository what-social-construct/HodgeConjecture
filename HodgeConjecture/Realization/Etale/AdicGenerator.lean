module

public import HodgeConjecture.Realization.Etale.AdicLimit
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Compatible cyclic coordinates for an ℓ-adic tower

Coordinates at each finite level which respect reduction give one
integral coordinate on the limit. Its rational extension uses the same
generator, including when ℓ is two.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleAdic.Tower

open TensorProduct

variable {ℓ : ℕ} [Fact ℓ.Prime] {A : Tower ℓ}

/-- An identification with the cyclic tower, including its transition maps. -/
structure Coordinates (A : Tower ℓ) where
  coord : ∀ n, A.obj n ≃+ ZMod (ℓ ^ n)
  comm : ∀ n (x : A.obj (n + 1)), coord n (A.step n x) =
    ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) (coord (n + 1) x)

namespace Coordinates

variable (c : Coordinates A)

/-- The least nonnegative representative of the coordinate at one level. -/
def representative (x : A.limit) (n : ℕ) : ℤ := (c.coord n (x.val n)).val

theorem representative_dvd (x : A.limit) (n : ℕ) :
    (ℓ : ℤ) ^ n ∣ c.representative x (n + 1) - c.representative x n := by
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff_dvd_sub, representative, representative,
    Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ← x.property n, c.comm]
  exact ZMod.cast_eq_val _

/-- Limit of the compatible residue representatives. -/
def value (x : A.limit) : ℤ_[ℓ] :=
  PadicInt.ofIntSeq (c.representative x)
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub _ ℓ (c.representative_dvd x))

theorem reduce_value (x : A.limit) (n : ℕ) :
    PadicInt.toZModPow n (c.value x) = c.coord n (x.val n) := by
  rw [value, PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ ℓ (c.representative_dvd x),
    representative,
    Int.cast_natCast, ZMod.natCast_zmod_val]

/-- The ℓ-adic integer with exactly the prescribed finite coordinates. -/
def integralEquiv : A.limit ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ] where
  toFun := c.value
  invFun r := ⟨fun n ↦ (c.coord n).symm (PadicInt.toZModPow n r), fun n ↦ by
    apply (c.coord n).injective
    rw [c.comm, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact PadicInt.cast_toZModPow _ _ (Nat.le_succ n) r⟩
  left_inv x := Subtype.ext (funext fun n ↦ (congrArg (c.coord n).symm
    (c.reduce_value x n)).trans ((c.coord n).symm_apply_apply _))
  right_inv r := PadicInt.ext_of_toZModPow.mp fun n ↦
    (c.reduce_value _ n).trans ((c.coord n).apply_symm_apply _)
  map_add' x y := by
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    rw [map_add, c.reduce_value, c.reduce_value, c.reduce_value]
    exact map_add (c.coord n) (x.val n) (y.val n)
  map_smul' r x := by
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    change PadicInt.toZModPow n (c.value (r • x)) = PadicInt.toZModPow n (r * c.value x)
    rw [map_mul, c.reduce_value, c.reduce_value]
    let : Module (ZMod (ℓ ^ n)) (A.obj n) := AddCommGroup.zmodModule (A.killed n)
    exact ZMod.map_smul (c.coord n) (PadicInt.toZModPow n r) (x.val n)

theorem integralEquiv_mod (x : A.limit) (n : ℕ) :
    PadicInt.toZModPow n (c.integralEquiv x) = c.coord n (x.val n) :=
  c.reduce_value x n

/-- The same coordinate after extending scalars to the ℓ-adic field. -/
def rationalEquiv : (ℚ_[ℓ] ⊗[ℤ_[ℓ]] A.limit) ≃ₗ[ℚ_[ℓ]] ℚ_[ℓ] :=
  (LinearEquiv.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _ c.integralEquiv).trans
    (AlgebraTensorModule.rid ℤ_[ℓ] ℚ_[ℓ] ℚ_[ℓ])

theorem rationalEquiv_tmul (a : ℚ_[ℓ]) (x : A.limit) :
    c.rationalEquiv (a ⊗ₜ[ℤ_[ℓ]] x) = a * (c.integralEquiv x : ℚ_[ℓ]) := by
  change c.integralEquiv x • a = _
  rw [Algebra.smul_def, mul_comm]
  rfl

end Coordinates

end HodgeConjecture.EtaleAdic.Tower
