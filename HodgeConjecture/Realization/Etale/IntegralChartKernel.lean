module

public import HodgeConjecture.Realization.Etale.KummerChartTower

/-!
# The integral signed chart kernel

Compatible families of signed chart classes have one unique ℓ-adic
coefficient. The groups outside the chart kernels may be infinite.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleAdic.Tower

attribute [local instance] residueModule stageModule

variable {ℓ : ℕ} [Fact ℓ.Prime] {A : Tower ℓ}

/-- Inside an arbitrary tower, compatible multiples of a primitive
family have a single ℓ-adic coordinate. -/
theorem existsUnique_multiple (v x : A.limit)
    (hi : ∀ n, Function.Injective (multiples v n))
    (h : ∀ n, ∃ k, multiples v n k = x.val n) : ∃! r : ℤ_[ℓ], r • v = x := by
  let k := fun n ↦ (h n).choose
  have hk (n : ℕ) : multiples v n (k n) = x.val n := (h n).choose_spec
  have hc (n : ℕ) : ((k (n + 1)).val : ZMod (ℓ ^ n)) = k n := by
    apply hi n
    rw [hk, ← x.property n, ← hk (n + 1), multiples_apply v (n + 1),
      map_nsmul, v.property]
    change ((k (n + 1)).val : ZMod (ℓ ^ n)) • v.val n = _
    rw [Nat.cast_smul_eq_nsmul]
  let a : ℕ → ℤ := fun n ↦ (k n).val
  have hd (n : ℕ) : (ℓ : ℤ) ^ n ∣ a (n + 1) - a n := by
    rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp only [a, Int.cast_natCast, ZMod.natCast_zmod_val, hc]
  let r := PadicInt.ofIntSeq a (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub a ℓ hd)
  have hr (n : ℕ) : PadicInt.toZModPow n r = k n := by
    unfold r
    rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ ℓ hd]
    simp only [a, Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨r, ?_, ?_⟩
  · apply Subtype.ext
    funext n
    change multiples v n (PadicInt.toZModPow n r) = x.val n
    rw [hr, hk]
  · intro s hs
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    rw [hr]
    exact hi n ((congrArg (fun t : A.limit ↦ t.val n) hs).trans (hk n).symm)

end HodgeConjecture.EtaleAdic.Tower

namespace HodgeConjecture.EtaleRuling

open AlgebraicGeometry CategoryTheory EtaleLine EtaleTate EtaleAdic.Tower QuadricEtale
open scoped TensorProduct

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The compatible signed family with the normalization of aVanishingCycle. -/
def integralCycle : integral ℓ 2 quadric :=
  integralPull ℓ 2 (projectiveLineProductSnd ℂ) (integralHyperplane ℓ) -
    integralPull ℓ 2 (projectiveLineProductFst ℂ) (integralHyperplane ℓ)

theorem multiples_integralCycle (n : ℕ) (k : ZMod (ℓ ^ n)) :
    multiples (integralCycle ℓ) n k = kummerPair ℓ n (-k, k) := by
  let v := (integralHyperplane ℓ).val n
  rw [multiples_apply, kummerPair, map_neg, map_neg, multiples_apply,
    map_nsmul, map_nsmul]
  change k.val • (stage ℓ 2 (projectiveLineProductSnd ℂ) n v -
    stage ℓ 2 (projectiveLineProductFst ℂ) n v) = _
  rw [smul_sub, sub_eq_add_neg, add_comm]

theorem multiples_integralCycle_injective (n : ℕ) :
    Function.Injective (multiples (integralCycle ℓ) n) := by
  intro a b h
  rw [multiples_integralCycle, multiples_integralCycle] at h
  exact congrArg Prod.snd (kummerPair_injective ℓ n h)

theorem integralCycle_restrict : integralPull ℓ 2 Δ (integralCycle ℓ) = 0 := by
  rw [integralCycle, map_sub, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← integralPull_comp, ← integralPull_comp, QuadricFixedDiagonal.diagonal_snd,
    QuadricFixedDiagonal.diagonal_fst, sub_self]

theorem integralCycle_chart (i j : Bool) :
    integralPull ℓ 2 (corner i j) (integralCycle ℓ) = 0 := by
  apply Subtype.ext
  funext n
  have h := (chartCoordinates ℓ n (-1, 1)).property i j
  rw [chartCoordinates_val, ← multiples_integralCycle] at h
  have hone : multiples (integralCycle ℓ) n 1 = (integralCycle ℓ).val n := by
    let := residueModule (tower ℓ 2 quadric) n
    exact one_smul (ZMod (ℓ ^ n)) _
  rw [hone] at h
  exact h

theorem integralCycle_rational :
    (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] integralCycle ℓ = normalizedCycle ℓ := by
  rw [integralCycle, TensorProduct.tmul_sub, normalizedCycle, aVanishingCycle,
    LinearMap.sub_apply, first, second, rationalHyperplane, pull, pull,
    LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]

/-- Integral signed coordinates in the common kernel of the diagonal and
all four charts. No assumption on the size of the full surface group. -/
theorem integral_signed_iff (x : integral ℓ 2 quadric) :
    (integralPull ℓ 2 Δ x = 0 ∧ ∀ i j, integralPull ℓ 2 (corner i j) x = 0) ↔
      ∃! r : ℤ_[ℓ], r • integralCycle ℓ = x := by
  constructor
  · rintro ⟨hd, hc⟩
    apply existsUnique_multiple _ _ (multiples_integralCycle_injective ℓ)
    intro n
    have hd' : stage ℓ 2 Δ n (x.val n) = 0 :=
      congrArg (fun t : integral ℓ 2 line ↦ t.val n) hd
    have hc' : ChartZeroAt ℓ n (x.val n) := fun i j ↦
      congrArg (fun t : integral ℓ 2 plane ↦ t.val n) (hc i j)
    obtain ⟨k, hk, _⟩ := (signedKummerAt_iff ℓ n _ hd').mp hc'
    exact ⟨k, (multiples_integralCycle ℓ n k).trans hk⟩
  · rintro ⟨r, rfl, _⟩
    constructor
    · rw [map_smul, integralCycle_restrict, smul_zero]
    · intro i j
      rw [map_smul, integralCycle_chart, smul_zero]

end HodgeConjecture.EtaleRuling
