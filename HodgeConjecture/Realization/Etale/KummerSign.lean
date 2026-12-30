module

public import HodgeConjecture.Realization.Etale.KummerBoundary
public import HodgeConjecture.Realization.Etale.IntegralChartKernel

/-!
# The sign of the Kummer and Mayer–Vietoris comparison

The ordered cover uses the X restriction minus the Y restriction. For that
same order on both paths, the Laurent coordinate gives the same class at
every level. On the quadric we take the second ruling minus the first.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleRuling

open AlgebraicGeometry CategoryTheory Opposite EtaleCohomology
open EtaleLine EtaleTate EtaleAdic.Tower QuadricEtale

attribute [local instance] grothendieck

variable (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)

/-- The same Mayer–Vietoris boundary as `clutch`, with μ_{ℓ^n} coefficients. -/
def clutchAt : H (mu ℓ n) 1 Overlap →+ H (mu ℓ n) 2 line :=
  EtalePair.boundary (mu ℓ n) EtaleLine.square (projectiveLineOverlap_isPullback ℂ)
    charts_cover 1

/-- One can take the Kummer boundary before or after clutching. -/
theorem kummer_clutch (u : bigUnits.obj.obj (op Overlap)) :
    kummer pL ℓ n (EtaleLine.boundary bigUnits u) = clutchAt ℓ n (kummerUnits pG ℓ n u) :=
  kummer_precomp pL ℓ n pG charts_shortExact.extClass u

/-- The coordinate itself fixes the generator, including its sign. -/
theorem integralHyperplane_clutch :
    (integralHyperplane ℓ).val n = clutchAt ℓ n (kummerUnits pG ℓ n coordinate) :=
  kummer_clutch ℓ n coordinate

/-- The opposite sign gives the same answer exactly at the levels of order one or two. -/
theorem integralHyperplane_neg_clutch_iff :
    (integralHyperplane ℓ).val n = -clutchAt ℓ n (kummerUnits pG ℓ n coordinate) ↔
      ℓ ^ n ∣ 2 := by
  rw [← integralHyperplane_clutch, ← add_eq_zero_iff_eq_neg, ← two_smul ℕ, hyperplane_order]

theorem multiples_clutch (k : ZMod (ℓ ^ n)) :
    multiples (integralHyperplane ℓ) n k =
      clutchAt ℓ n (kummerUnits pG ℓ n (k.val • coordinate)) := by
  rw [multiples_apply, integralHyperplane_clutch, map_nsmul, map_nsmul]

/-- The two original prime-level parametrizations agree coefficient by coefficient. -/
theorem lineClass_eq_kummerChart (k : Fin ℓ) :
    lineClass ℓ k = kummerChart ℓ (k.val : ZMod (ℓ ^ 1)) := by
  apply Subtype.ext
  rw [kummerChart_val, multiples_clutch, ZMod.val_natCast_of_lt (by rw [pow_one]; exact k.isLt)]
  rfl

theorem signedChart_lineClass (k : Fin ℓ) :
    signedChart ℓ (lineClass ℓ k) = signedKummer ℓ (k.val : ZMod (ℓ ^ 1)) := by
  rw [lineClass_eq_kummerChart]
  rfl

theorem signedChart_lineClass_val (k : Fin ℓ) :
    (signedChart ℓ (lineClass ℓ k)).val = kummerPair ℓ 1 (-(k.val : ZMod (ℓ ^ 1)), k.val) := by
  rw [signedChart_lineClass, signedKummer_val]

/-- Each stage of the integral signed cycle is the second pullback of the
clutched coordinate minus its first pullback. -/
theorem integralCycle_clutch :
    (integralCycle ℓ).val n =
      stage ℓ 2 (projectiveLineProductSnd ℂ) n (clutchAt ℓ n (kummerUnits pG ℓ n coordinate)) -
      stage ℓ 2 (projectiveLineProductFst ℂ) n (clutchAt ℓ n (kummerUnits pG ℓ n coordinate)) := by
  rw [← integralHyperplane_clutch]
  rfl

end HodgeConjecture.EtaleRuling
