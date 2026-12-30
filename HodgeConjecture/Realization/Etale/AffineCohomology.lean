module

public import HodgeConjecture.Realization.Etale.AffineOverlaps
public import HodgeConjecture.Realization.Etale.AffineUnitVanishing
public import HodgeConjecture.Realization.Etale.KummerObstruction

/-!
# The punctured line and the cylinder in degree one

The punctured line contributes at least ℓ distinct Kummer classes.
There are at most ℓ on its product with the affine line.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleRuling

open AlgebraicGeometry CategoryTheory Opposite EtaleCohomology CategoryTheory.Limits
open EtaleLine
open EtaleTate

def Bounded (A : Type*) (n : ℕ) : Prop := Finite A ∧ Nat.card A ≤ n

theorem Bounded.of_injection {A B : Type*} {n : ℕ} (h : Bounded B n)
    (f : A → B) (hf : Function.Injective f) : Bounded A n := by
  have := h.1
  exact ⟨Finite.of_injective f hf, (Nat.card_le_card_of_injective f hf).trans h.2⟩

theorem Bounded.exhaust {A B : Type*} {n : ℕ} (h : Bounded B n)
    {f : A → B} (hf : Function.Injective f) (g : Fin n → A) (hg : Function.Injective g) :
    Function.Surjective f := by
  have := h.1
  have hc : Nat.card B ≤ Nat.card (Fin n) := by
    rw [Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin]
    exact h.2
  intro b
  obtain ⟨k, hk⟩ := ((hf.comp hg).bijective_of_nat_card_le hc).surjective b
  exact ⟨g k, hk⟩

variable (ℓ : ℕ) [Fact ℓ.Prime]

abbrev E (i : ℕ) (X : Scheme.{0}) := H (mu ℓ 1) i X
abbrev res (i : ℕ) {X Y : Scheme.{0}} (f : X ⟶ Y) : E ℓ i Y ⟶ E ℓ i X :=
  ((cohomology i).obj (mu ℓ 1)).map f.op

theorem res_res (i : ℕ) {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : E ℓ i Z) : res ℓ i f (res ℓ i g x) = res ℓ i (f ≫ g) x := by
  rw [res, res, res, op_comp, Functor.map_comp, AddCommGrpCat.comp_apply]

theorem res_injective (i : ℕ) {X Y : Scheme.{0}} (f : X ⟶ Y) (s : Y ⟶ X)
    (hs : s ≫ f = 𝟙 Y) : Function.Injective (res ℓ i f) := by
  have h : Function.LeftInverse (res ℓ i s) (res ℓ i f) := by
    intro x
    rw [res_res, hs, res, op_id, CategoryTheory.Functor.map_id]
    rfl
  exact h.injective

theorem bound_iso (i : ℕ) {X Y : Scheme.{0}} (e : X ≅ Y) (h : Bounded (E ℓ i Y) ℓ) :
    Bounded (E ℓ i X) ℓ :=
  h.of_injection _ (res_injective ℓ i e.inv e.hom e.hom_inv_id)

theorem chart_first : Subsingleton (E ℓ 1 Chart) := by
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨u, rfl⟩ := kummerUnits_surjective pA ℓ 1 chart_subsingleton x
  rw [kummerUnits_zero_iff, pow_one]
  let e := affineUnits (.of (Polynomial ℂ))
  obtain ⟨y, hy⟩ := chart_power ℓ (Fact.out : ℓ.Prime).pos (e u).toMul
  refine ⟨e.symm (Additive.ofMul y), e.injective ?_⟩
  rw [map_nsmul, AddEquiv.apply_symm_apply]
  apply Additive.toMul.injective
  rw [toMul_nsmul]
  exact hy.symm

def puncturedClass (k : Fin ℓ) : E ℓ 1 Overlap :=
  kummerUnits pG ℓ 1 (k.val • coordinate)

private theorem punctured_le {k j : Fin ℓ} (hle : j.val ≤ k.val)
    (he : puncturedClass ℓ k = puncturedClass ℓ j) : k.val = j.val := by
  have h : kummerUnits pG ℓ 1 ((k.val - j.val) • coordinate) = 0 := by
    refine add_right_cancel (show _ + puncturedClass ℓ j = 0 + puncturedClass ℓ j from ?_)
    unfold puncturedClass
    rw [← map_add, ← add_smul, Nat.sub_add_cancel hle, zero_add]
    exact he
  rw [kummerUnits_zero_iff, pow_one] at h
  obtain ⟨y, hy⟩ := h
  have hd : ℓ ∣ (k.val - j.val) := by
    apply dvd_of_laurent (p := value y) (c := 1) one_ne_zero
    rw [← value_nsmul, hy, value_nsmul, value_coordinate, LaurentPolynomial.T_pow,
      mul_one, map_one, one_mul]
  have hz := Nat.eq_zero_of_dvd_of_lt hd (by omega)
  omega

theorem punctured_injective : Function.Injective (puncturedClass ℓ) := by
  intro k j he
  apply Fin.ext
  rcases le_total j.val k.val with h|h
  · exact punctured_le ℓ h he
  · exact (punctured_le ℓ h he.symm).symm

/-- An explicit list of ℓ representatives bounds H¹ of the cylinder. -/
theorem cylinder_first : Bounded (E ℓ 1 cylinder) ℓ := by
  apply bound_iso ℓ 1 cylinderIso
  let R := CommRingCat.of (Polynomial Laurent)
  let p := cylinderIso.inv ≫ pullback.fst pG pA ≫ pG
  let g := (kummerUnits p ℓ 1).comp (affineUnits R).symm.toAddMonoidHom
  have hg : Function.Surjective g :=
    (kummerUnits_surjective p ℓ 1 affine_cylinder).comp (affineUnits R).symm.surjective
  let reps : Fin ℓ → Additive Rˣ := fun k ↦
    Additive.ofMul (((LaurentPolynomial.isUnit_T (R := ℂ) k.val).map Polynomial.C).unit)
  have hs : Function.Surjective (fun k ↦ g (reps k)) := by
    intro z
    obtain ⟨x, rfl⟩ := hg z
    obtain ⟨k, y, hy⟩ := cylinder_representative ℓ (Fact.out : ℓ.Prime).pos x.toMul
    have he : x = reps k + ℓ • Additive.ofMul y := by
      apply Additive.toMul.injective
      rw [toMul_add, toMul_nsmul]
      exact Units.ext hy
    have hk : ℓ • g (Additive.ofMul y) = 0 := by
      simpa only [pow_one] using killed (mu_killed ℓ 1) 1 (Spec R) (g (Additive.ofMul y))
    exact ⟨k, by rw [he, map_add, map_nsmul, hk, add_zero]⟩
  exact ⟨Finite.of_surjective _ hs, (Nat.card_le_card_of_surjective _ hs).trans
    (by rw [Nat.card_eq_fintype_card, Fintype.card_fin])⟩

theorem cylinder_generated :
    Function.Surjective (res ℓ 1 (pullback.fst pG pA)) :=
  (cylinder_first ℓ).exhaust (res_injective ℓ 1 _ _ (atOneA_fst pG))
    (puncturedClass ℓ) (punctured_injective ℓ)

end HodgeConjecture.EtaleRuling
