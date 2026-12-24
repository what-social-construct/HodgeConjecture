module

public import HodgeConjecture.Geometry.MonomialBaseChange
public import HodgeConjecture.Realization.Chow.ToricResidualExclusion

/-!
# Coordinate support of a morphism fixed by every label flip

On a chart with fixed denominator, an anti-invariant numerator gives
a ratio equal to its own negative on the fixed subscheme. Over ℚ this
forces the ratio to vanish. Applied to label flips, this distinguishes
the endpoints of every supported arrow.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ToricResidualExclusion

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MonomialChart
open ProjectiveToric DiagonalWeights DiagonalToric AddMonoidAlgebra

/-- A fixed and a negated degree-one coordinate cannot both be supported
on a fixed morphism if two is a unit. -/
theorem not_mem_negated_of_fixed {A σ : Type} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜] (htwo : IsUnit (2 : A))
    (g : 𝒜 →+*ᵍ 𝒜)
    (hg : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒜).map g)
    {x z : A} (hx : x ∈ 𝒜 1) (hz : z ∈ 𝒜 1) (he : g x = x) (hn : g z = -z)
    {Y : Scheme.{0}} (f : Y ⟶ Proj 𝒜) (hf : f ≫ Proj.map g hg = f) (y : Y)
    (hy : f y ∈ Proj.basicOpen 𝒜 x) : f y ∉ Proj.basicOpen 𝒜 z := by
  let ι := Proj.awayι 𝒜 x hx Nat.zero_lt_one
  let a := MonomialAction.onChart g he
  have hs : Spec.map (CommRingCat.ofHom a) ≫ ι = ι ≫ Proj.map g hg :=
    (MonomialAction.onChart_square g hg he hx hx).w
  let u := Y.fromSpecResidueField y ≫ f
  have hr : Set.range u ⊆ Set.range ι := by
    rintro _ ⟨w, rfl⟩
    change f (Y.fromSpecResidueField y w) ∈ ι.opensRange
    rwa [Scheme.fromSpecResidueField_apply, show ι.opensRange = _ from
      Proj.opensRange_awayι 𝒜 x hx Nat.zero_lt_one]
  let t := IsOpenImmersion.lift ι u hr
  have ht : t ≫ ι = u := IsOpenImmersion.lift_fac _ _ hr
  have hfix : t ≫ Spec.map (CommRingCat.ofHom a) = t := by
    apply (cancel_mono ι).mp
    rw [Category.assoc, hs, ← Category.assoc, ht]
    unfold u
    rw [Category.assoc, hf]
  let φ := (Spec.preimage t).hom
  let r := dehomogenize 𝒜 hx z
  have har : a r = -r := by
    have h₁ : a r = dehomogenize 𝒜 hx (g z) := by
      unfold r a
      rw [dehomogenize_of_mem 𝒜 hx hz, MonomialAction.onChart_mk _ _ _ hx]
      exact (dehomogenize_of_mem 𝒜 hx (g.map_mem hz)).symm
    rw [h₁, hn, map_neg]
  have hzero : φ r = 0 := by
    have heq := congrArg Spec.preimage hfix
    rw [Spec.preimage_comp, Spec.preimage_map] at heq
    have hm : φ (a r) = φ r := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom heq) r
    rw [har, map_neg] at hm
    have h₂ : IsUnit (2 : Y.residueField y) := by
      simpa only [← one_add_one_eq_two, map_add, map_one] using
        (htwo.map (dehomogenize 𝒜 hx)).map φ
    apply h₂.mul_right_inj.mp
    rw [mul_zero, two_mul, ← neg_eq_iff_add_eq_zero]
    exact hm
  intro hz'
  let w : Spec (Y.residueField y) := default
  have hw : t w ∈ ι ⁻¹ᵁ Proj.basicOpen 𝒜 z := by
    change (t ≫ ι) w ∈ Proj.basicOpen 𝒜 z
    rw [ht]
    change f (Y.fromSpecResidueField y w) ∈ _
    rwa [Scheme.fromSpecResidueField_apply]
  have hrz : Away.isLocalizationElem hx hz = r := by
    unfold r Away.isLocalizationElem
    rw [dehomogenize_of_mem 𝒜 hx hz]
    congr 1
    exact pow_one _
  rw [show ι ⁻¹ᵁ Proj.basicOpen 𝒜 z = _ from
    Proj.awayι_preimage_basicOpen (𝒜 := 𝒜) hx Nat.zero_lt_one hz Nat.zero_lt_one,
    hrz, ← Spec.map_preimage t] at hw
  apply (PrimeSpectrum.mem_basicOpen _ _).mp hw
  change φ r ∈ w.asIdeal
  rw [hzero]
  exact Ideal.zero_mem _

variable {I : Type} [DecidableEq I] [Fintype I] [Nontrivial I] {Y : Scheme.{0}}

theorem supported_unique_of_all_flips (f : Y ⟶ variety ℚ I)
    (hf : ∀ i : I, f ≫ flipAction i = f) (y : Y) {a b c d : I}
    (h : supported ℚ (f y) a b) (h' : supported ℚ (f y) c d) : a = c ∧ b = d := by
  obtain ⟨t, ht⟩ := exists_ne a
  have hb := not_mem_chart_of_translation_fixed ℚ a (flipCharacter a)
    (flipCharacter_ne_one ht.symm) f (hf a) y
  have hab : a ≠ b := by rintro rfl; exact hb h
  have had : a ≠ d := by rintro rfl; exact no_composable_pair ℚ hb h' h
  have hbc : b ≠ c := by rintro rfl; exact no_composable_pair ℚ hb h h'
  have key (i : I) (hi : i = a ∨ i = b) (hic : i ≠ c) (hid : i ≠ d) : False := by
    let χ := (flipCharacter i).comp (exponent I).toMultiplicative
    let g := MonomialAction.gradedMap (degree weight) (RingHom.id ℚ) χ
    have he : g (entry ℚ c d) = entry ℚ c d := by
      rw [entry, coordinate, MonomialAction.gradedMap_single, map_one, one_mul]
      change single _ (↑((-1 : ℚˣ) ^ (weight (c,d) i)) : ℚ) = _
      simp [weight, hic, hid]
    have hn : g (entry ℚ a b) = -entry ℚ a b := by
      rw [entry, coordinate, MonomialAction.gradedMap_single, map_one, one_mul]
      change single _ (↑((-1 : ℚˣ) ^ (weight (a,b) i)) : ℚ) = _
      rcases hi with rfl | rfl <;> simp [weight, hab, hab.symm]
    have htwo : IsUnit (2 : DiagonalToric.Ring ℚ I) := by
      simpa only [← one_add_one_eq_two, map_add, map_one] using
        (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0)).map
          (algebraMap ℚ (DiagonalToric.Ring ℚ I))
    exact not_mem_negated_of_fixed htwo g (MonomialAction.irrelevant_le _ _ _)
      (entry_mem ℚ c d) (entry_mem ℚ a b) he hn f (hf i) y h' h
  exact ⟨by_contra fun hne ↦ key a (.inl rfl) hne had,
    by_contra fun hne ↦ key b (.inr rfl) hbc hne⟩

end HodgeConjecture.ToricResidualExclusion
