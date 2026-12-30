module

public import HodgeConjecture.Realization.Etale.LaurentUnits
public import HodgeConjecture.Realization.DeRham.ProjectiveLineChern

/-!
# Degree on the transition Picard group of the complex projective line

Every Laurent unit is a constant times a power of the coordinate.
A constant comes from a chart, and the residue of the logarithmic
differential recovers the exponent, including its sign.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.ProjectiveLineTransition

open LaurentPolynomial ProjectiveLineDeRham

/-- The coordinate transition with logarithmic residue one. -/
def generator : TransitionPicard ℂ :=
  transitionClass ℂ (Additive.ofMul (LaurentDeRham.variableUnit ℂ))

private def monomial : ℤ →+ Additive (LaurentPolynomial ℂ)ˣ where
  toFun j := Additive.ofMul (isUnit_T j).unit
  map_zero' := Additive.toMul.injective (Units.ext T_zero)
  map_add' i j := Additive.toMul.injective (Units.ext (T_add i j))

private theorem powers_surjective : Function.Surjective (zmultiplesHom _ generator) := by
  intro x
  obtain ⟨u, rfl⟩ := (QuotientAddGroup.mk'_surjective (chartCoboundary ℂ).range) x
  obtain ⟨b, j, hj⟩ := EtaleRuling.laurent_unit u.toMul
  have h : monomial 1 = Additive.ofMul (LaurentDeRham.variableUnit ℂ) :=
    Additive.toMul.injective (Units.ext rfl)
  refine ⟨j, ?_⟩
  rw [zmultiplesHom_apply, generator, ← h]
  refine (map_zsmul (transitionClass ℂ) j (monomial 1)).symm.trans ?_
  rw [← monomial.apply_int]
  apply (QuotientAddGroup.mk'_eq_mk' (chartCoboundary ℂ).range).mpr
  let v := Additive.ofMul (Units.map (Polynomial.C (R := ℂ)).toMonoidHom b)
  refine ⟨_, ⟨(0, v), rfl⟩, ?_⟩
  change monomial j + (chartUnitMap ℂ (chartInfinityRingMap ℂ) v -
    chartUnitMap ℂ (chartZeroRingMap ℂ) 0) = u
  rw [map_zero, sub_zero, add_comm]
  apply Additive.toMul.injective
  apply Units.ext
  change chartInfinityRingMap ℂ (Polynomial.C b.val) * T j = u.toMul.val
  rw [hj]
  change invert (Polynomial.toLaurent (Polynomial.C b.val)) * T j = _
  rw [Polynomial.toLaurent_C, invert_C]

private theorem residue_multiple (j : ℤ) :
    cechResidue ℂ (firstChern ℂ (j • generator)) = (j : ℂ) := by
  rw [map_zsmul, map_zsmul]
  change j • cechResidue ℂ (chernCoordinate ℂ) = _
  rw [cechResidue_chernCoordinate, zsmul_eq_mul, mul_one]

theorem powers_bijective : Function.Bijective (zmultiplesHom _ generator) := by
  refine ⟨?_, powers_surjective⟩
  intro i j h
  apply Int.cast_injective (α := ℂ)
  rw [← residue_multiple, ← residue_multiple]
  exact congrArg (fun x ↦ cechResidue ℂ (firstChern ℂ x)) h

/-- Tensor powers of the coordinate give all the transition classes uniquely. -/
def powers : ℤ ≃+ TransitionPicard ℂ :=
  AddEquiv.ofBijective (zmultiplesHom _ generator) powers_bijective

theorem powers_apply (j : ℤ) : powers j = j • generator := rfl

theorem residue_powers (j : ℤ) :
    cechResidue ℂ (firstChern ℂ (powers j)) = (j : ℂ) :=
  residue_multiple j

theorem deRham_injective : Function.Injective (firstChern ℂ) := by
  intro x y h
  obtain ⟨i, rfl⟩ := powers.surjective x
  obtain ⟨j, rfl⟩ := powers.surjective y
  apply congrArg powers
  apply Int.cast_injective (α := ℂ)
  rw [← residue_powers, ← residue_powers, h]

end HodgeConjecture.ProjectiveLineTransition
