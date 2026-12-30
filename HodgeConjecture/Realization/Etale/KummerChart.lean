module

public import HodgeConjecture.Realization.Etale.KummerRestriction
public import HodgeConjecture.Realization.Etale.SignedChart

/-!
# The Kummer image in the chart kernel at the prime level

Multiples of the Kummer hyperplane give coordinates on the two-chart
kernel of the line. On the quadric their two pullbacks exhaust the joint
kernel of all four chart restrictions. In the diagonal kernel the same
statement holds for the signed difference, with a unique coefficient.

This comparison identifies images. It does not assume a sign convention
for interchanging the Mayer–Vietoris and Kummer connecting morphisms.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleRuling

open EtaleLine EtaleAdic.Tower QuadricEtale

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The prime-level Kummer hyperplane gives unambiguous additive coordinates
on the subgroup trivial on the two affine charts. -/
def kummerChart : ZMod (ℓ ^ 1) ≃+ lineKernel ℓ := by
  let g := multiples (integralHyperplane ℓ) 1
  let f : ZMod (ℓ ^ 1) →+ lineKernel ℓ := g.codRestrict (lineKernel ℓ) (by
    intro k
    rw [show g k = k.val • (integralHyperplane ℓ).val 1 from multiples_apply _ _ _]
    exact (lineKernel ℓ).nsmul_mem (hyperplane_mem_lineKernel ℓ) _)
  have hi : Function.Injective f := by
    intro a b e
    exact multiples_injective (integralHyperplane ℓ) (hyperplane_order ℓ) 1
      (congrArg Subtype.val e)
  have := (line_kernel_bound ℓ).1
  refine AddEquiv.ofBijective f (hi.bijective_of_nat_card_le ?_)
  rw [lineKernel_card, Nat.card_eq_fintype_card, ZMod.card, pow_one]

theorem kummerChart_val (k : ZMod (ℓ ^ 1)) :
    (kummerChart ℓ k).val = multiples (integralHyperplane ℓ) 1 k := rfl

theorem kummerChart_one :
    (kummerChart ℓ 1).val = (integralHyperplane ℓ).val 1 := by
  have : Fact (1 < ℓ ^ 1) := ⟨by rw [pow_one]; exact (Fact.out : ℓ.Prime).one_lt⟩
  rw [kummerChart_val, multiples_apply, ZMod.val_one, one_smul]

theorem kummerPair_chart (a b : ZMod (ℓ ^ 1)) :
    kummerPair ℓ 1 (a, b) = chartPair ℓ (kummerChart ℓ a, kummerChart ℓ b) := rfl

/-- The Kummer pair has exactly the chart-trivial image, even without a
bound on the full cohomology of the quadric. -/
theorem range_kummerPair :
    Set.range (kummerPair ℓ 1) = {x : E ℓ 2 quadric | ChartZero ℓ x} := by
  ext x
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    rw [kummerPair_chart]
    exact chartPair_zero ℓ _
  · intro hx
    obtain ⟨⟨a, b⟩, rfl⟩ := (chartZero_iff ℓ x).mp hx
    exact ⟨((kummerChart ℓ).symm a, (kummerChart ℓ).symm b), by
      rw [kummerPair_chart, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]⟩

/-- A signed Kummer multiple with the second-minus-first convention. -/
def signedKummer (k : ZMod (ℓ ^ 1)) : DiagonalKernel ℓ :=
  signedChart ℓ (kummerChart ℓ k)

theorem signedKummer_val (k : ZMod (ℓ ^ 1)) :
    (signedKummer ℓ k).val = kummerPair ℓ 1 (-k, k) := by
  rw [kummerPair_chart, map_neg]
  rfl

theorem range_signedKummer : Set.range (signedKummer ℓ) = Set.range (signedChart ℓ) := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨kummerChart ℓ k, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨(kummerChart ℓ).symm a, by rw [signedKummer, AddEquiv.apply_symm_apply]⟩

/-- In the diagonal kernel the chart-trivial classes have exactly one
signed Kummer coefficient. The assertion includes ℓ = 2. -/
theorem signedKummer_iff (x : DiagonalKernel ℓ) :
    ChartZero ℓ x.val ↔ ∃! k, kummerPair ℓ 1 (-k, k) = x.val := by
  constructor
  · intro hx
    obtain ⟨a, ha, _⟩ := (signedChart_iff ℓ x).mp hx
    refine ⟨(kummerChart ℓ).symm a, ?_, ?_⟩
    · dsimp only
      rw [← signedKummer_val, signedKummer, AddEquiv.apply_symm_apply, ha]
    · intro k hk
      rw [← signedKummer_val] at hk
      have he : signedKummer ℓ k = x := Subtype.ext hk
      exact (kummerChart ℓ).eq_symm_apply.mpr
        (signedChart_injective ℓ (he.trans ha.symm))
  · rintro ⟨k, hk, _⟩
    rw [← hk, kummerPair_chart]
    exact chartPair_zero ℓ _

end HodgeConjecture.EtaleRuling
