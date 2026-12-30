module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Units
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Kummer representatives on a punctured affine line

Clearing the Laurent denominators of a unit and its inverse shows that
their polynomial parts multiply to a power of X. The exponent of T
modulo m then classifies units modulo m-th powers.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HodgeConjecture.EtaleRuling

open LaurentPolynomial

abbrev Laurent := LaurentPolynomial ℂ

theorem laurent_unit (a : Laurentˣ) :
    ∃ (b : ℂˣ) (j : ℤ), a.val = C b.val * T j := by
  obtain ⟨m, f, hf⟩ := exists_T_pow (a : Laurent)
  obtain ⟨n, g, hg⟩ := exists_T_pow (a⁻¹ : Laurentˣ).val
  have h : f * g = Polynomial.X ^ (m + n) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hf, hg, mul_mul_mul_comm, Units.mul_inv, one_mul,
      ← T_add, Polynomial.toLaurent_X_pow, Nat.cast_add]
  obtain ⟨j, _, hj⟩ := (dvd_prime_pow Polynomial.prime_X (m+n)).mp (dvd_of_mul_right_eq g h)
  obtain ⟨u, hu⟩ := hj.symm
  obtain ⟨b, hb, hbu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  refine ⟨hb.unit, (j : ℤ) - m, ?_⟩
  apply (isUnit_T (R := ℂ) m).mul_left_inj.mp
  rw [← hf, ← hu, map_mul, Polynomial.toLaurent_X_pow, ← hbu,
    Polynomial.toLaurent_C, mul_assoc, ← T_add, sub_add_cancel, mul_comm]
  rfl

/-- Representatives modulo m-th powers, including m = 1. -/
theorem laurent_representative (m : ℕ) (hm : 0 < m) (a : Laurentˣ) :
    ∃ (k : Fin m) (y : Laurentˣ), a.val = T (k.val : ℤ) * y.val ^ m := by
  obtain ⟨b, j, hj⟩ := laurent_unit a
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (b : ℂ) hm
  have hz' : IsUnit z := (isUnit_pow_iff hm.ne').mp (hz.symm ▸ b.isUnit)
  let q := j / (m : ℤ)
  let k : Fin m := ⟨(j % (m : ℤ)).toNat, by
    have : 0 < (m : ℤ) := by exact_mod_cast hm
    have := Int.emod_lt_of_pos j this
    omega⟩
  have he : j = (k.val : ℤ) + m * q := by
    change j = ((j % (m : ℤ)).toNat : ℤ) + m * (j / m)
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_add_mul_ediv]
  refine ⟨k, ((hz'.map C).mul (isUnit_T q)).unit, ?_⟩
  change (a : Laurent) = T (k.val : ℤ) * (C z * T q) ^ m
  rw [hj, mul_pow, ← map_pow, hz, T_pow, he, T_add, mul_left_comm]

end HodgeConjecture.EtaleRuling
