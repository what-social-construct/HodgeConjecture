module

public import HodgeConjecture.Realization.Etale.QuadricCollision

/-!
# Signed classes in the joint chart kernel

Within the kernel of diagonal restriction there are exactly ℓ classes
that vanish on the four charts. This computation also works at ℓ = 2.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleRuling

open AlgebraicGeometry CategoryTheory Opposite EtaleCohomology CategoryTheory.Limits
open EtaleLine

open QuadricEtale

variable (ℓ : ℕ) [Fact ℓ.Prime]

abbrev DiagonalKernel := {x : E ℓ 2 quadric // res ℓ 2 Δ x = 0}

theorem diagonal_chartPair (ab : lineKernel ℓ × lineKernel ℓ) :
    res ℓ 2 Δ (chartPair ℓ ab) = ab.1.val + ab.2.val := by
  rw [chartPair, map_add, firstClass, secondClass, res_res, res_res,
    show Δ ≫ pullback.fst pL pL = 𝟙 line from pullback.diagonal_fst _,
    show Δ ≫ pullback.snd pL pL = 𝟙 line from pullback.diagonal_snd _,
    res, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- The sign is second ruling minus first, as for aVanishingCycle. -/
def signedChart (a : lineKernel ℓ) : DiagonalKernel ℓ :=
  ⟨chartPair ℓ (-a, a), by rw [diagonal_chartPair]; exact neg_add_cancel a.val⟩

theorem signedChart_injective : Function.Injective (signedChart ℓ) := by
  intro a b h
  exact congrArg Prod.snd (chartPair_injective ℓ (congrArg Subtype.val h))

theorem signedChart_iff (x : DiagonalKernel ℓ) :
    ChartZero ℓ x.val ↔ ∃! a, signedChart ℓ a = x := by
  constructor
  · intro hx
    obtain ⟨⟨a,b⟩, hab⟩ := (chartZero_iff ℓ _).mp hx
    have h : a.val + b.val = 0 :=
      (diagonal_chartPair ℓ (a,b)).symm.trans ((congrArg (res ℓ 2 Δ) hab).trans x.property)
    have ha : a = -b := Subtype.ext (eq_neg_of_add_eq_zero_left h)
    subst a
    have e : signedChart ℓ b = x := Subtype.ext hab
    exact ⟨b, e, fun _ he ↦ signedChart_injective ℓ (he.trans e.symm)⟩
  · rintro ⟨a, rfl, _⟩
    exact chartPair_zero ℓ (-a,a)

theorem signedChart_card :
    Nat.card {x : DiagonalKernel ℓ // ChartZero ℓ x.val} = ℓ := by
  let f : lineKernel ℓ → {x : DiagonalKernel ℓ // ChartZero ℓ x.val} :=
    fun a ↦ ⟨signedChart ℓ a, chartPair_zero ℓ (-a,a)⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ h ↦ signedChart_injective ℓ (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      obtain ⟨a, ha, _⟩ := (signedChart_iff ℓ x).mp hx
      exact ⟨a, Subtype.ext ha⟩
  exact (Nat.card_eq_of_bijective f hf).symm.trans (lineKernel_card ℓ)

theorem primeBound_iff_signedChart :
    PrimeQuadricBound ℓ ↔ Function.Surjective (signedChart ℓ) := by
  constructor
  · intro h x
    exact ((signedChart_iff ℓ x).mp ((primeBound_iff_chartZero ℓ).mp h x.val)).exists
  · intro h
    apply (primeBound_iff_residualCollision ℓ).mpr
    intro x hx
    obtain ⟨a, ha⟩ := h ⟨x,hx⟩
    apply (collision_iff_zero ℓ x hx).mpr
    have he : chartPair ℓ (-a,a) = x := congrArg Subtype.val ha
    rw [← he]
    exact chartPair_zero ℓ _ false false

theorem primeBound_iff_diagonal_card :
    PrimeQuadricBound ℓ ↔ Nat.card (DiagonalKernel ℓ) = ℓ := by
  rw [primeBound_iff_signedChart]
  constructor
  · intro h
    exact (Nat.card_eq_of_bijective _ ⟨signedChart_injective ℓ, h⟩).symm.trans (lineKernel_card ℓ)
  · intro h
    have := Nat.finite_of_card_ne_zero (h.trans_ne (Fact.out : ℓ.Prime).ne_zero)
    exact ((signedChart_injective ℓ).bijective_of_nat_card_le
      (h.trans (lineKernel_card ℓ).symm).le).surjective

end HodgeConjecture.EtaleRuling
