module

public import HodgeConjecture.Geometry.NormalityDescent
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Normality of homogeneous localizations and projective spectra

In a graded domain, divisibility between homogeneous fractions of degree
zero can be checked after forgetting the grading. It suffices that every
allowed denominator has an allowed homogeneous component. Both powers of
a homogeneous element and the complement of a prime ideal satisfy this
condition. Normality then descends from the ordinary localization.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.ProjNormality

open AlgebraicGeometry HomogeneousLocalization DirectSum
open scoped nonZeroDivisors

universe u v

variable {A : Type u} [CommRing A] {σ : Type v} [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜] {S : Submonoid A}

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
private theorem clear_denominators (hS : S ≤ A⁰)
    (a b : NumDenSameDeg 𝒜 S) (g : A) (t : S) :
    (mk b).val = (mk a).val * IsLocalization.mk' (Localization S) g t ↔
      (a.den.val * b.num.val) * t.val = (a.num.val * b.den.val) * g := by
  rw [val_mk, val_mk, Localization.mk_eq_mk', ← IsLocalization.mk'_mul,
    IsLocalization.mk'_eq_iff_eq, (IsLocalization.injective (Localization S) hS).eq_iff]
  simp only [Submonoid.coe_mul, mul_comm, mul_left_comm]

/-- Ordinary localization reflects divisibility on homogeneous fractions of
degree zero whenever allowed denominators have an allowed component. -/
theorem dvd_of_val_dvd (hS : S ≤ A⁰)
    (hc : ∀ t : S, ∃ d, (decompose 𝒜 t.val d : A) ∈ S)
    (a b : HomogeneousLocalization 𝒜 S) (h : a.val ∣ b.val) : a ∣ b := by
  obtain ⟨a, rfl⟩ := mk_surjective a
  obtain ⟨b, rfl⟩ := mk_surjective b
  obtain ⟨z, hz⟩ := h
  obtain ⟨g, t, rfl⟩ := IsLocalization.exists_mk'_eq S z
  have he := (clear_denominators 𝒜 hS a b g t).mp hz
  obtain ⟨d, hd⟩ := hc t
  let v : NumDenSameDeg 𝒜 S := ⟨d, decompose 𝒜 g d, decompose 𝒜 t.val d, hd⟩
  refine ⟨mk v, val_injective S ?_⟩
  rw [val_mul, val_mk v, Localization.mk_eq_mk']
  apply (clear_denominators 𝒜 hS a b _ _).mpr
  have hc' := congrArg (fun w ↦ (decompose 𝒜 w (a.deg + b.deg + d) : A)) he
  dsimp only at hc'
  rw [coe_decompose_mul_add_of_left_mem 𝒜 (SetLike.mul_mem_graded a.den.2 b.num.2),
      coe_decompose_mul_add_of_left_mem 𝒜 (SetLike.mul_mem_graded a.num.2 b.den.2)] at hc'
  exact hc'

/-- Integral closure descends to the homogeneous localization. -/
theorem normal (hS : S ≤ A⁰) [IsDomain A] [IsIntegrallyClosed A]
    (hc : ∀ t : S, ∃ d, (decompose 𝒜 t.val d : A) ∈ S) :
    IsIntegrallyClosed (HomogeneousLocalization 𝒜 S) := by
  let : IsDomain (Localization S) := IsLocalization.isDomain_of_le_nonZeroDivisors _ hS
  let : IsIntegrallyClosed (Localization S) :=
    isIntegrallyClosed_of_isLocalization _ S hS
  exact MonomialNormality.of_dvd (algebraMap _ (Localization S)) (val_injective S)
    (dvd_of_val_dvd 𝒜 hS hc)

variable [IsDomain A]

/-- All localizations used for projective stalks are domains. -/
theorem atPrime_isDomain (P : Ideal A) [P.IsPrime] :
    IsDomain (AtPrime 𝒜 P) := by
  let : IsDomain (Localization P.primeCompl) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ P.primeCompl_le_nonZeroDivisors
  exact Function.Injective.isDomain (algebraMap _ (Localization P.primeCompl))
    (val_injective _)

/-- The degree-zero part of the localization at a prime is integrally closed. -/
theorem atPrime [IsIntegrallyClosed A] (P : Ideal A) [P.IsPrime] :
    IsIntegrallyClosed (AtPrime 𝒜 P) := by
  classical
  apply normal 𝒜 P.primeCompl_le_nonZeroDivisors
  intro t
  by_contra h
  apply t.property
  rw [← sum_support_decompose 𝒜 t.val]
  apply Ideal.sum_mem
  intro d _
  by_contra hd
  exact h ⟨d, hd⟩

/-- The normality statement on projective affine charts. -/
theorem away [IsIntegrallyClosed A] {f : A} {n : ℕ} (hf : f ∈ 𝒜 n) (h0 : f ≠ 0) :
    IsIntegrallyClosed (Away 𝒜 f) := by
  apply normal 𝒜 (S := Submonoid.powers f)
  · rintro _ ⟨i, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero i h0)
  · rintro ⟨_, ⟨i, rfl⟩⟩
    refine ⟨i • n, ?_⟩
    rw [decompose_of_mem_same 𝒜 (SetLike.pow_mem_graded i hf)]
    exact ⟨i, rfl⟩

theorem stalk_isDomain (x : Proj 𝒜) : IsDomain ((Proj 𝒜).presheaf.stalk x) := by
  let := atPrime_isDomain 𝒜 x.asHomogeneousIdeal.toIdeal
  let e := (Proj.stalkIso 𝒜 x).commRingCatIsoToRingEquiv
  exact e.injective.isDomain e

/-- Every local ring of the projective spectrum of an integrally closed
graded domain is integrally closed. -/
theorem stalk [IsIntegrallyClosed A] (x : Proj 𝒜) :
    IsIntegrallyClosed ((Proj 𝒜).presheaf.stalk x) := by
  let := atPrime 𝒜 x.asHomogeneousIdeal.toIdeal
  exact IsIntegrallyClosed.of_equiv (Proj.stalkIso 𝒜 x).symm.commRingCatIsoToRingEquiv

end HodgeConjecture.ProjNormality

end
