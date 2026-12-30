module

public import HodgeConjecture.Realization.Etale.LineKummer
public import HodgeConjecture.Realization.Etale.QuadricProjector
public import HodgeConjecture.Realization.Etale.QuadricSmallSite

/-!
# A Kummer normalization of the signed ruling class

The section with first coordinate zero detects the signed class before any
cardinality estimate. Both sections together give the upper bound on the
line from the upper bound on the surface. Thus the surface estimate alone
suffices to identify the entire kernel.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricEtale

open AlgebraicGeometry EtaleTate EtaleLine

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Second ruling minus first ruling, with the Laurent coordinate convention. -/
def normalizedCycle : Surface ℓ := aVanishingCycle ℓ (rationalHyperplane ℓ)

theorem normalizedCycle_ne_zero : normalizedCycle ℓ ≠ 0 :=
  signed_ne_zero ℓ (rationalHyperplane_ne_zero ℓ)

theorem normalizedCycle_properties :
    restrict ℓ (normalizedCycle ℓ) = 0 ∧
    swap ℓ (normalizedCycle ℓ) = -normalizedCycle ℓ ∧
    probe ℓ (normalizedCycle ℓ) = rationalHyperplane ℓ ∧
    signedProjector ℓ (normalizedCycle ℓ) = normalizedCycle ℓ :=
  ⟨restrict_aVanishingCycle ℓ _, swap_aVanishingCycle ℓ _, probe_signed ℓ _,
    signedProjector_signed ℓ _⟩

local notation "L" n:arg => EtaleAdic.Tower.obj (tower ℓ 2 (projectiveLine ℂ)) n
local notation "Q" n:arg => EtaleAdic.Tower.obj (tower ℓ 2 (projectiveLineProduct ℂ)) n

/-- Two independent Kummer classes at each finite level. -/
def kummerPair (n : ℕ) (x : ZMod (ℓ ^ n) × ZMod (ℓ ^ n)) : Q n :=
  stage ℓ 2 (projectiveLineProductFst ℂ) n
      (EtaleAdic.Tower.multiples (integralHyperplane ℓ) n x.1) +
    stage ℓ 2 (projectiveLineProductSnd ℂ) n
      (EtaleAdic.Tower.multiples (integralHyperplane ℓ) n x.2)

theorem kummerPair_injective (n : ℕ) : Function.Injective (kummerPair ℓ n) := by
  have := point ℓ n
  have hi := EtaleAdic.Tower.multiples_injective (A := tower ℓ 2 (projectiveLine ℂ))
    (integralHyperplane ℓ) (hyperplane_order ℓ) n
  intro x y h
  let m := EtaleAdic.Tower.multiples (integralHyperplane ℓ) n
  have e : (m x.1, m x.2) = (m y.1, m y.2) :=
    (QuadricTorsion.sections_leftInverse ℓ n).injective h
  exact Prod.ext (hi (congrArg Prod.fst e)) (hi (congrArg Prod.snd e))

theorem kummerPair_bijective (h : QuadricBound ℓ) (n : ℕ) :
    Function.Bijective (kummerPair ℓ n) := by
  have := (h n).1
  apply (kummerPair_injective ℓ n).bijective_of_nat_card_le
  have hc : Nat.card (ZMod (ℓ ^ n)) = ℓ ^ n := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [Nat.card_prod, hc, ← sq]
  exact (h n).2

/-- The two sections give a split injection L × L → Q at each level. -/
theorem lineBound_of_quadric (h : QuadricBound ℓ) : LineBound ℓ := by
  intro n
  have := point ℓ n
  have := (h n).1
  have hi := (QuadricTorsion.sections_leftInverse ℓ n).injective
  have : Finite (L n × L n) := Finite.of_injective _ hi
  refine ⟨Finite.of_injective (fun x : L n ↦ (x, x)) (fun _ _ e ↦ congrArg Prod.fst e), ?_⟩
  have hc := (Nat.card_le_card_of_injective _ hi).trans (h n).2
  rw [Nat.card_prod, ← sq] at hc
  exact (Nat.pow_le_pow_iff_left two_ne_zero).mp hc

/-- No choice of line coordinates is required. -/
theorem normalized_vanishing_line (h : SmallQuadricBound ℓ) :
    LinearMap.range (swap ℓ - 1) = LinearMap.ker (restrict ℓ) ∧
    LinearMap.ker (restrict ℓ) = Submodule.span ℚ_[ℓ] {normalizedCycle ℓ} ∧
    normalizedCycle ℓ ≠ 0 := by
  have hq := quadricBound_of_small ℓ h
  have hl := lineBound_of_quadric ℓ hq
  have e := vanishing_line ℓ (coordinates ℓ hl) hq
  rw [generator, coordinates_symm_one] at e
  exact e

end HodgeConjecture.QuadricEtale
