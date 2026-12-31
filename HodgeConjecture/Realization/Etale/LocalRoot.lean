module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Roots of unity over a local ring

The residue of a root comes from the algebraically closed base field.
The geometric sum in the difference of powers is then a unit, so this
constant lifts the root even when the local ring has nilpotents.
-/

@[expose] public section

set_option autoImplicit false

namespace HodgeConjecture.EtaleCohomology

open IsLocalRing

/-- In a local algebra over an algebraically closed field of characteristic
zero, every root of unity comes from the field. -/
theorem root_local {k R : Type} [Field k] [IsAlgClosed k] [CharZero k] [CommRing R]
    [IsLocalRing R] (j : k →+* R) {m : ℕ} (hm : 0 < m) (x : R) (hx : x ^ m = 1) :
    ∃ c : k, j c = x := by
  let φ := (residue R).comp j
  let : Algebra k (ResidueField R) := φ.toAlgebra
  have hr : residue R x ^ m = 1 := by rw [← map_pow, hx, map_one]
  have hi : IsIntegral k (residue R x) :=
    IsIntegral.of_pow hm (by rw [hr]; exact isIntegral_one)
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := k) (K := integralClosure k (ResidueField R))).2
      (⟨residue R x, hi⟩ : integralClosure k (ResidueField R))
  have he : φ c = residue R x := congrArg Subtype.val hc
  have hc' : c ^ m = 1 := φ.injective (by rw [map_pow, he, hr, map_one])
  have hu : IsUnit (∑ i ∈ Finset.range m, j c ^ i * x ^ (m - 1 - i)) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    change residue R (j c) = residue R x at he
    simp only [map_sum, map_mul, map_pow, he, geom_sum₂_self]
    refine mul_ne_zero ?_ (pow_ne_zero _ ?_)
    · rw [← map_natCast φ m, ← map_zero φ]
      exact φ.injective.ne (Nat.cast_ne_zero.mpr hm.ne')
    · intro hz
      rw [hz, zero_pow hm.ne'] at hr
      exact zero_ne_one hr
  refine ⟨c, sub_eq_zero.mp (hu.mul_left_cancel ?_)⟩
  rw [geom_sum₂_mul, ← map_pow, hc', map_one, hx, sub_self, mul_zero]

end HodgeConjecture.EtaleCohomology
