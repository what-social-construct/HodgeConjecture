module

public import HodgeConjecture.LinearAlgebra.InvolutionSplitting
public import HodgeConjecture.LinearAlgebra.RestrictedVariations

/-!
# Recovering the alternating component from exchange and readings

On a subspace D assume that zero reading implies fixed by T. Then
two inputs in D with the same reading have the same (1-T)/2 component.
Use a pair of algebraic representatives exchanged after realization.
There is no assumption that T lifts to the entire algebraic source.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.ExchangeReadings

open InvolutionSplitting

variable {H Z W : Type*} [AddCommGroup H] [Module ℚ H] [AddCommGroup Z] [Module ℚ Z]
    [AddCommGroup W] [Module ℚ W] (cl : Z →ₗ[ℚ] H) (T : Module.End ℚ H)
    (D : Submodule ℚ H) (w : H →ₗ[ℚ] W)

/-- Only the first realization must belong to D. -/
def pairs : Submodule ℚ (Z × Z) :=
  let f := cl.comp (LinearMap.fst ℚ Z Z)
  D.comap f ⊓ LinearMap.ker (cl.comp (LinearMap.snd ℚ Z Z) - T.comp f)

theorem mem_pairs (p : Z × Z) :
    p ∈ pairs cl T D ↔ cl p.1 ∈ D ∧ cl p.2 = T (cl p.1) := by
  change _ ∧ cl p.2 - T (cl p.1) = 0 ↔ _
  rw [sub_eq_zero]
  rfl

/-- Readings available from pairs that satisfy the exchange square. -/
def readings : Submodule ℚ W :=
  (pairs cl T D).map (w.comp (cl.comp (LinearMap.fst ℚ Z Z)))

theorem mem_readings (t : W) :
    t ∈ readings cl T D w ↔ ∃ a b, cl a ∈ D ∧ cl b = T (cl a) ∧ w (cl a) = t := by
  constructor
  · rintro ⟨⟨a,b⟩, hp, he⟩
    exact ⟨a, b, ((mem_pairs _ _ _ _).mp hp).1, ((mem_pairs _ _ _ _).mp hp).2, he⟩
  · rintro ⟨a,b,ha,hb,he⟩
    exact ⟨(a,b), (mem_pairs _ _ _ _).mpr ⟨ha,hb⟩, he⟩

theorem sign_of_negative {x : H} (hx : T x = -x) : sign T x = x := by
  rw [sign_fixed_iff, average_apply, hx, add_neg_cancel, smul_zero]

variable (detect : ∀ x ∈ D, w x = 0 → T x = x)

include detect in
theorem sign_of_equal {x y : H} (hx : x ∈ D) (hy : y ∈ D) (he : w x = w y) :
    sign T x = sign T y := by
  have h := detect (x - y) (D.sub_mem hx hy) (by rw [map_sub, he, sub_self])
  rw [← sub_eq_zero, ← map_sub, sign_apply, h, sub_self, smul_zero]

include detect in
theorem realize_pair {a b : Z} (ha : cl a ∈ D) (hb : cl b = T (cl a))
    {x : H} (hx : x ∈ D) (he : w (cl a) = w x) :
    cl ((1 / 2 : ℚ) • (a - b)) = sign T x := by
  rw [← sign_of_equal T D w detect ha hx he, sign_apply, map_smul, map_sub, hb]

include detect in
/-- One linear choice works simultaneously for all attainable readings.
It is made on the space of pairs, before taking the half-difference. -/
theorem exists_lift :
    ∃ s : W →ₗ[ℚ] Z, ∀ x ∈ D, w x ∈ readings cl T D w → cl (s (w x)) = sign T x := by
  let r := w.comp (cl.comp (LinearMap.fst ℚ Z Z))
  obtain ⟨g, hg⟩ := RestrictedVariations.exists_section r (pairs cl T D)
  refine ⟨(1 / 2 : ℚ) • ((LinearMap.fst ℚ Z Z - LinearMap.snd ℚ Z Z).comp g), ?_⟩
  rintro x hx ⟨p,hp,he⟩
  change r p = w x at he
  have h := hg p hp
  rw [he] at h
  obtain ⟨ha,hb⟩ := (mem_pairs _ _ _ _).mp h.1
  exact realize_pair cl T D w detect ha hb hx h.2

/-- If the failure of exact anti-invariance has representative c, add
half of c to any representative of the sign component. -/
theorem add_half_defect {x : H} {a c : Z} (ha : cl a = sign T x)
    (hc : cl c = x + T x) : cl (a + (1 / 2 : ℚ) • c) = x := by
  rw [map_add, ha, map_smul, hc, ← average_apply, add_comm]
  exact LinearMap.congr_fun (InvolutionSplitting.sum T) x

include detect in
/-- A class may be anti-invariant only modulo the algebraic image. -/
theorem negative_mod_iff {x : H} (hx : x ∈ D) (hn : x + T x ∈ LinearMap.range cl) :
    x ∈ LinearMap.range cl ↔ w x ∈ readings cl T D w := by
  obtain ⟨c, hc⟩ := hn
  constructor
  · rintro ⟨a, rfl⟩
    exact (mem_readings _ _ _ _ _).mpr
      ⟨a, c - a, hx, by rw [map_sub, hc, add_sub_cancel_left], rfl⟩
  · intro h
    obtain ⟨s, hs⟩ := exists_lift cl T D w detect
    exact ⟨_, add_half_defect cl T (hs x hx h) hc⟩

include detect in
/-- For an anti-invariant vector this test is also necessary. -/
theorem negative_iff {x : H} (hx : x ∈ D) (hn : T x = -x) :
    x ∈ LinearMap.range cl ↔ w x ∈ readings cl T D w :=
  negative_mod_iff cl T D w detect hx (by rw [hn, add_neg_cancel]; exact Submodule.zero_mem _)

variable (ℓ : H →ₗ[ℚ] ℚ)

/-- Normalize a single algebraic sample by its own scalar reading. -/
def onePair (a b : Z) : H →ₗ[ℚ] Z :=
  ℓ.smulRight ((ℓ (cl a))⁻¹ • (1 / 2 : ℚ) • (a - b))

theorem onePair_apply (a b : Z) (x : H) :
    onePair cl ℓ a b x = (ℓ x / ℓ (cl a)) • (1 / 2 : ℚ) • (a - b) := by
  rw [onePair, LinearMap.smulRight_apply, ← mul_smul, div_eq_mul_inv (ℓ x)]

/-- A scalar reading needs just one sample with nonzero value. -/
theorem realize_onePair (hℓ : ∀ x ∈ D, ℓ x = 0 → T x = x)
    {a b : Z} (ha : cl a ∈ D) (hb : cl b = T (cl a)) (hne : ℓ (cl a) ≠ 0)
    {x : H} (hx : x ∈ D) : cl (onePair cl ℓ a b x) = sign T x := by
  let c := ℓ x / ℓ (cl a)
  have h := realize_pair cl T D ℓ hℓ (a := c • a) (b := c • b)
    (by rw [map_smul]; exact D.smul_mem _ ha)
    (by rw [map_smul, map_smul, hb, map_smul]) hx
    (by rw [map_smul, map_smul, smul_eq_mul]; exact div_mul_cancel₀ _ hne)
  rw [onePair_apply, smul_comm, smul_sub]
  exact h

end HodgeConjecture.ExchangeReadings
