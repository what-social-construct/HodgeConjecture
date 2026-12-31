module

public import HodgeConjecture.Realization.Etale.TwistedQuotient

/-!
# A prime-level witness for failure of the combined fixed-locus test

Only ℓ-torsion admitting a compatible sequence of ℓ-power lifts can
survive rationalization. The whole sequence can be chosen in one
exchange eigenspace, including when ℓ = 2.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleRuling

open AlgebraicGeometry CategoryTheory EtaleCohomology EtaleAdic EtaleTate QuadricFixedDiagonal
open scoped TensorProduct

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "B" => H bigUnits 2 quadric
abbrev unitsPull₂ {X Y : Scheme.{0}} (f : X ⟶ Y) : H bigUnits 2 Y ⟶ H bigUnits 2 X :=
  ((cohomology 2).obj bigUnits).map f.op

local notation "d" => unitsPull₂ Δ
local notation "s" => unitsPull₂ (Iso.hom (exchange ℂ))

private theorem swap_twice (x : B) : s (s x) = x := by
  change (s ≫ s) x = x
  unfold unitsPull₂
  rw [← Functor.map_comp, ← op_comp, exchange_comp, op_id, CategoryTheory.Functor.map_id]
  rfl

private theorem diagonal_swap (x : B) : d (s x) = d x := by
  change (s ≫ d) x = _
  unfold unitsPull₂
  rw [← Functor.map_comp, ← op_comp, show Δ ≫ (exchange ℂ).hom = Δ from diagonal_exchange ℂ]

theorem rationalCorner_iff_integralTateKernel :
    RationalCorner ℓ ↔ ∀ z : Tate ℓ B, integralTatePull ℓ Δ z = 0 → z = 0 := by
  constructor
  · intro h z _
    exact ((rationalCorner_iff_tate ℓ).mp h).elim _ _
  · intro h
    apply (rationalCorner_iff_tateKernel ℓ).mpr
    have hz (x : LinearMap.ker (rationalTatePull ℓ Δ)) : x = 0 := by
      obtain ⟨⟨z, a⟩, ha⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ_[ℓ])
        (TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] (Tate ℓ B) 1) x.val
      change a.val • x.val = (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] z at ha
      rw [← algebraMap_smul ℚ_[ℓ]] at ha
      have he := congrArg (rationalTatePull ℓ Δ) ha
      rw [map_smul, show rationalTatePull ℓ Δ x.val = 0 from x.property, smul_zero,
        rationalTatePull, LinearMap.baseChange_tmul, eq_comm, Tate.one_tmul_eq_zero] at he
      rw [h z he, TensorProduct.tmul_zero, smul_eq_zero,
        or_iff_right (IsLocalization.map_units ℚ_[ℓ] a).ne_zero] at ha
      exact Subtype.ext ha
    exact ⟨fun a b ↦ (hz a).trans (hz b).symm⟩

/-- One nonzero prime obstruction, with all lifts in a single sign and
vanishing on the diagonal. -/
def SignedTowerWitness : Prop :=
  ∃ z : ℕ → B, z 0 = 0 ∧ (∀ n, ℓ • z (n + 1) = z n) ∧
    (∀ n, d (z n) = 0) ∧ ((∀ n, s (z n) = z n) ∨ (∀ n, s (z n) = -z n)) ∧
    z 1 ≠ 0

omit [Fact ℓ.Prime] in
private theorem signed_sequence_zero (h : ¬ SignedTowerWitness ℓ)
    (z : ℕ → B) (hz : z 0 = 0) (hc : ∀ n, ℓ • z (n + 1) = z n)
    (hd : ∀ n, d (z n) = 0) (hs : (∀ n, s (z n) = z n) ∨ (∀ n, s (z n) = -z n))
    (n : ℕ) : z n = 0 := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    by_contra hn
    apply h
    refine ⟨fun k ↦ z (n + k), ih, fun k ↦ hc (n + k), fun k ↦ hd (n + k), ?_, hn⟩
    exact hs.imp (fun e k ↦ e (n + k)) (fun e k ↦ e (n + k))

/-- Failure can be detected in a single exchange sign at the first
nonzero level. Cancellation of two takes place only after rationalizing. -/
theorem rationalCorner_iff_no_signedTower : RationalCorner ℓ ↔ ¬ SignedTowerWitness ℓ := by
  constructor
  · rintro h ⟨z, hz, hc, hd, _, h₁⟩
    have he := (rationalCorner_iff_integralTateKernel ℓ).mp h (Tate.ofSequence z hz hc)
      (Tate.ext hd)
    exact h₁ (congrArg (fun t : Tate ℓ B ↦ t.entry 1) he)
  · intro h
    apply (rationalCorner_iff_integralTateKernel ℓ).mpr
    intro z hd
    have hd' (n : ℕ) : d (z.entry n) = 0 :=
      congrArg (fun t : Tate ℓ (H bigUnits 2 line) ↦ t.entry n) hd
    have hp := signed_sequence_zero ℓ h (fun n ↦ z.entry n + s (z.entry n))
      (by rw [z.entry_zero, map_zero, add_zero])
      (fun n ↦ by rw [smul_add, ← map_nsmul, z.step])
      (fun n ↦ by rw [map_add, diagonal_swap, hd', add_zero])
      (.inl fun n ↦ by rw [map_add, swap_twice, add_comm])
    have hm := signed_sequence_zero ℓ h (fun n ↦ z.entry n - s (z.entry n))
      (by rw [z.entry_zero, map_zero, sub_zero])
      (fun n ↦ by rw [smul_sub, ← map_nsmul, z.step])
      (fun n ↦ by rw [map_sub, diagonal_swap, sub_self])
      (.inr fun n ↦ by rw [map_sub, swap_twice, neg_sub])
    have h₂ : z + z = 0 := by
      apply Tate.ext
      intro n
      change z.entry n + z.entry n = 0
      exact (congrArg (z.entry n + ·) (sub_eq_zero.mp (hm n))).trans (hp n)
    have ht := congrArg (TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] (Tate ℓ B) 1) h₂
    rw [map_add, map_zero, ← two_smul ℚ_[ℓ],
      (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : ℚ_[ℓ]) ≠ 0)).smul_eq_zero] at ht
    exact (Tate.one_tmul_eq_zero z).mp ht

/-- Failure forces unbounded order on one and the same product chart.
Conversely any such sequence already obstructs the rational line. -/
theorem not_rationalCorner_iff_chart_orders :
    ¬ RationalCorner ℓ ↔
    ∃ (z : ℕ → B) (i j : Bool), z 0 = 0 ∧ (∀ n, ℓ • z (n + 1) = z n) ∧
      (∀ n, d (z n) = 0) ∧ ((∀ n, s (z n) = z n) ∨ (∀ n, s (z n) = -z n)) ∧
      ∀ n, addOrderOf (unitsPull₂ (corner i j) (z n)) = ℓ ^ n := by
  rw [rationalCorner_iff_no_signedTower, not_not]
  constructor
  · rintro ⟨z, hz, hc, hd, hs, h₁⟩
    have hj : ∃ i j, unitsPull₂ (corner i j) (z 1) ≠ 0 := by
      by_contra! he
      exact h₁ (detect_prime_torsion ℓ _ ((hc 0).trans hz) he)
    obtain ⟨i, j, hj⟩ := hj
    refine ⟨z, i, j, hz, hc, hd, hs, ?_⟩
    let t := Tate.ofSequence z hz hc
    rintro (_ | n)
    · rw [hz, map_zero, addOrderOf_zero, pow_zero]
    · apply addOrderOf_eq_prime_pow
      · rw [← map_nsmul, show (ℓ ^ n : ℕ) • z (n + 1) = z 1 by
          rw [Nat.add_comm n 1]
          exact t.shift 1 n]
        exact hj
      · rw [← map_nsmul, show (ℓ ^ (n + 1) : ℕ) • z (n + 1) = 0 from
          (t.val (n + 1)).property, map_zero]
  · rintro ⟨z, i, j, hz, hc, hd, hs, ho⟩
    refine ⟨z, hz, hc, hd, hs, fun he ↦ ?_⟩
    have h₁ := ho 1
    rw [he, map_zero, addOrderOf_zero, pow_one] at h₁
    exact (Fact.out : ℓ.Prime).ne_one h₁.symm

/-- It suffices to bound the orders along each individual compatible
family on the plane. The bound may depend on the family. -/
theorem rationalCorner_of_plane_bounds
    (h : ∀ z : Tate ℓ (H bigUnits 2 plane), ∃ k : ℕ, ∀ n, addOrderOf (z.entry n) ≤ k) :
    RationalCorner ℓ := by
  by_contra hn
  obtain ⟨z, i, j, hz, hc, _, _, ho⟩ := (not_rationalCorner_iff_chart_orders ℓ).mp hn
  obtain ⟨k, hk⟩ := h (integralTatePull ℓ (corner i j) (Tate.ofSequence z hz hc))
  have he : addOrderOf (unitsPull₂ (corner i j) (z k)) ≤ k := hk k
  rw [ho] at he
  exact (Nat.lt_two_pow_self (n := k)).not_ge
    ((Nat.pow_le_pow_left (Fact.out : ℓ.Prime).two_le k).trans he)

end HodgeConjecture.EtaleRuling
