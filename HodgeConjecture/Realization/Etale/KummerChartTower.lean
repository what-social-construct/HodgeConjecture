module

public import HodgeConjecture.Realization.Etale.QuadricObstruction
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Kummer coordinates on the joint chart kernel at every finite level

Representatives modulo ℓ in H¹ of the units give representatives modulo
ℓ^n by repeated division. The resulting bound on the Kummer image is
attained by the two independent ruling classes.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleRuling

open AlgebraicGeometry CategoryTheory Opposite EtaleCohomology CategoryTheory.Limits
open EtaleLine

open QuadricEtale EtaleTate EtaleAdic.Tower

private theorem representatives_pow {A D : Type*} [AddCommGroup A] (m : ℕ)
    (r : D → A) (h : ∀ a, ∃ d b, a = r d + m • b) (n : ℕ) :
    ∃ s : (Fin n → D) → A, ∀ a, ∃ d b, a = s d + (m ^ n : ℕ) • b := by
  induction n with
  | zero =>
    exact ⟨fun _ ↦ 0, fun a ↦ ⟨Fin.elim0, a, by rw [pow_zero, one_smul, zero_add]⟩⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨fun d ↦ r (d 0) + m • s (fun i ↦ d i.succ), fun a ↦ ?_⟩
    obtain ⟨d, b, rfl⟩ := h a
    obtain ⟨e, c, rfl⟩ := hs b
    refine ⟨Fin.cons d e, c, ?_⟩
    simp only [Fin.cons_zero, Fin.cons_succ, smul_add, ← mul_smul, pow_succ', add_assoc]

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "R" n:arg => ZMod (ℓ ^ n) × ZMod (ℓ ^ n)
local notation "Q" n:arg => EtaleAdic.Tower.obj (tower ℓ 2 quadric) n

theorem coordinates_card (n : ℕ) : Nat.card (R n) = (ℓ ^ n) ^ 2 := by
  have h : Nat.card (ZMod (ℓ ^ n)) = ℓ ^ n := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [Nat.card_prod, h, sq]

private theorem prime_representatives :
    ∃ r : R 1 → H bigUnits 1 quadric, ∀ a, ∃ d b, a = r d + ℓ • b := by
  have hr (d : R 1) : ∃ a, kummer pQ ℓ 1 a = kummerPair ℓ 1 d :=
    (kummerObstruction_zero_iff pQ ℓ 1 _).mp (kummerPair_obstruction ℓ 1 d)
  let r := fun d ↦ (hr d).choose
  refine ⟨r, fun a ↦ ?_⟩
  have ha : kummer pQ ℓ 1 a ∈ Set.range (kummerPair ℓ 1) := by
    rw [range_kummerPair]
    exact kummer_chartZeroAt ℓ 1 a
  obtain ⟨d, hd⟩ := ha
  have he : kummer pQ ℓ 1 (a - r d) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact (hd.symm.trans (hr d).choose_spec.symm)
  rw [kummer_zero_iff, pow_one] at he
  obtain ⟨b, hb⟩ := he
  exact ⟨d, b, by rw [hb, add_comm, sub_add_cancel]⟩

theorem chart_bound (n : ℕ) :
    Bounded {x : Q n // ChartZeroAt ℓ n x} ((ℓ ^ n) ^ 2) := by
  obtain ⟨r, hr⟩ := prime_representatives ℓ
  obtain ⟨s, hs⟩ := representatives_pow ℓ r hr n
  let f : (Fin n → R 1) → {x : Q n // ChartZeroAt ℓ n x} :=
    fun d ↦ ⟨kummer pQ ℓ n (s d), kummer_chartZeroAt ℓ n _⟩
  have hf : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := (chartZeroAt_iff_kummer ℓ n x).mp hx
    obtain ⟨d, b, rfl⟩ := hs a
    refine ⟨d, Subtype.ext ?_⟩
    change kummer pQ ℓ n (s d) = kummer pQ ℓ n (s d + (ℓ ^ n : ℕ) • b)
    rw [map_add, map_nsmul, (tower ℓ 2 quadric).killed n, add_zero]
  refine ⟨Finite.of_surjective _ hf, (Nat.card_le_card_of_surjective _ hf).trans ?_⟩
  rw [Nat.card_fun, Nat.card_fin, coordinates_card, pow_one, ← pow_mul,
    Nat.mul_comm 2 n, pow_mul]

/-- The two chosen Kummer classes parametrize the classes trivial on all
four charts, without requiring generation of the entire surface group. -/
def chartCoordinates (n : ℕ) : (R n) ≃ {x : Q n // ChartZeroAt ℓ n x} := by
  let f : (R n) → {x : Q n // ChartZeroAt ℓ n x} := fun a ↦
    ⟨kummerPair ℓ n a, (chartZeroAt_iff_obstruction ℓ n _).mpr
      (kummerPair_obstruction ℓ n a)⟩
  have hi : Function.Injective f := fun _ _ h ↦ kummerPair_injective ℓ n (congrArg Subtype.val h)
  have := (chart_bound ℓ n).1
  exact Equiv.ofBijective f (hi.bijective_of_nat_card_le
    ((chart_bound ℓ n).2.trans (coordinates_card ℓ n).ge))

theorem chartCoordinates_val (n : ℕ) (a : R n) :
    (chartCoordinates ℓ n a).val = kummerPair ℓ n a := rfl

theorem chartZeroAt_card (n : ℕ) : Nat.card {x : Q n // ChartZeroAt ℓ n x} = (ℓ ^ n) ^ 2 :=
  (Nat.card_congr (chartCoordinates ℓ n)).symm.trans (coordinates_card ℓ n)

theorem chartZeroAt_iff_unique (n : ℕ) (x : Q n) :
    ChartZeroAt ℓ n x ↔ ∃! a, kummerPair ℓ n a = x := by
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := (chartCoordinates ℓ n).surjective ⟨x, hx⟩
    have he : kummerPair ℓ n a = x := congrArg Subtype.val ha
    exact ⟨a, he, fun _ h ↦ kummerPair_injective ℓ n (h.trans he.symm)⟩
  · rintro ⟨a, rfl, _⟩
    exact (chartCoordinates ℓ n a).property

theorem diagonal_kummerPair (n : ℕ) (a b : ZMod (ℓ ^ n)) :
    stage ℓ 2 Δ n (kummerPair ℓ n (a, b)) =
      multiples (integralHyperplane ℓ) n (a + b) := by
  have h (f : quadric ⟶ line) (hf : Δ ≫ f = 𝟙 line) (x : (tower ℓ 2 line).obj n) :
      stage ℓ 2 Δ n (stage ℓ 2 f n x) = x := by
    rw [← AddCommGrpCat.comp_apply, ← stage_comp, hf, stage_id]
    rfl
  rw [kummerPair, map_add, h _ (QuadricFixedDiagonal.diagonal_fst ℂ),
    h _ (QuadricFixedDiagonal.diagonal_snd ℂ), map_add]

/-- Signed multiples exhaust the chart kernel inside the diagonal kernel
at every level, including ℓ = 2 and the trivial level n = 0. -/
theorem signedKummerAt_iff (n : ℕ) (x : Q n) (hx : stage ℓ 2 Δ n x = 0) :
    ChartZeroAt ℓ n x ↔ ∃! k, kummerPair ℓ n (-k, k) = x := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩, rfl, _⟩ := (chartZeroAt_iff_unique ℓ n x).mp h
    rw [diagonal_kummerPair] at hx
    have hab : a = -b := eq_neg_of_add_eq_zero_left
      (multiples_injective (integralHyperplane ℓ) (hyperplane_order ℓ) n
        (hx.trans (map_zero _).symm))
    subst a
    exact ⟨b, rfl, fun _ hk ↦ congrArg Prod.snd (kummerPair_injective ℓ n hk)⟩
  · rintro ⟨k, rfl, _⟩
    exact (chartCoordinates ℓ n (-k,k)).property

end HodgeConjecture.EtaleRuling
