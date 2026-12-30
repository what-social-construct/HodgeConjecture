module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Local roots of units on the small étale site

Adjoin a root of T^m - u over the ring of global sections, then pull
the finite étale cover back along the affinization morphism. The
scheme need not be affine.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleTate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Kummer

open Polynomial

variable {R : Type} [CommRing R] (m : ℕ) (u : Rˣ)

/-- Adjoin an m-th root of a global unit. -/
abbrev rootRing := AdjoinRoot (X ^ m - C (u : R))

theorem root_pow :
    AdjoinRoot.root (X ^ m - C (u : R)) ^ m = algebraMap R (rootRing m u) u := by
  have h := AdjoinRoot.eval₂_root (X ^ m - C (u : R))
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h
  exact h

theorem root_unit (hm : 0 < m) :
    IsUnit (AdjoinRoot.root (X ^ m - C (u : R))) := by
  apply (isUnit_pow_iff hm.ne').mp
  rw [root_pow]
  exact u.isUnit.map _

theorem root_etale (hm : 0 < m) (hinv : IsUnit (m : R)) :
    Algebra.Etale R (rootRing m u) := by
  let f := X ^ m - C (u : R)
  let P : StandardEtalePair R :=
    ⟨f, monic_X_pow_sub_C (u : R) hm.ne', derivative f, 1, 0, 1, by simp⟩
  have hd : IsUnit (AdjoinRoot.mk f (derivative f)) := by
    rw [show derivative f = C (m : R) * X ^ (m - 1) from by
      simp only [f, derivative_sub, derivative_C, sub_zero, derivative_X_pow], map_mul, map_pow]
    exact (hinv.map (AdjoinRoot.of f)).mul ((root_unit m u hm).pow _)
  let e := (IsLocalization.atUnit (AdjoinRoot f)
    (Localization.Away (AdjoinRoot.mk f (derivative f))) _ hd).restrictScalars R
  exact Algebra.Etale.of_equiv (P.equivAwayAdjoinRoot.trans e.symm)

theorem root_faithful (hm : 0 < m) : FaithfulSMul R (rootRing m u) := by
  cases subsingleton_or_nontrivial R with
  | inl h =>
    exact (faithfulSMul_iff_algebraMap_injective R _).mpr (Function.injective_of_subsingleton _)
  | inr h =>
    apply AdjoinRoot.faithfulSMul_of_monic_of_degree_pos (monic_X_pow_sub_C (u : R) hm.ne')
    rw [degree_X_pow_sub_C hm]
    exact_mod_cast hm

/-- In the pullback of a morphism of affine schemes along the affinization
of Y, the two induced ring maps on the base agree. -/
theorem affinization_comp (Y : Scheme.{0}) {S : CommRingCat.{0}}
    (f : Γ(Y, ⊤) ⟶ S) :
    f ≫ (Scheme.ΓSpecIso S).inv ≫ (pullback.snd Y.toSpecΓ (Spec.map f)).appTop =
      (pullback.fst Y.toSpecΓ (Spec.map f)).appTop := by
  rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop, ← pullback.condition,
    Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Iso.inv_hom_id_assoc]

/-- If m is invertible on Y, every unit on Y has an m-th root on
a finite étale surjective cover. -/
theorem exists_finite_cover (Y : Scheme.{0}) (m : ℕ) (hm : 0 < m)
    (hinv : IsUnit (m : Γ(Y, ⊤))) (u : Γ(Y, ⊤)ˣ) :
    ∃ (Z : Scheme.{0}) (p : Z ⟶ Y), IsFinite p ∧ Etale p ∧ Surjective p ∧
      ∃ v : Γ(Z, ⊤)ˣ, v ^ m = Units.map p.appTop.hom.toMonoidHom u := by
  let S := CommRingCat.of (rootRing m u)
  let f : Γ(Y, ⊤) ⟶ S := CommRingCat.ofHom (algebraMap Γ(Y, ⊤) (rootRing m u))
  have hmonic := monic_X_pow_sub_C (u : Γ(Y, ⊤)) hm.ne'
  have : IsFinite (Spec.map f) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr hmonic.finite_adjoinRoot)
  have : Etale (Spec.map f) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr (root_etale m u hm hinv))
  have : Surjective (Spec.map f) := by
    have := root_faithful m u hm
    have := AdjoinRoot.isIntegral_of_monic hmonic
    exact ⟨Algebra.IsIntegral.comap_surjective Γ(Y, ⊤) (rootRing m u)⟩
  let Z := pullback Y.toSpecΓ (Spec.map f)
  let p := pullback.fst Y.toSpecΓ (Spec.map f)
  let g : S ⟶ Γ(Z, ⊤) :=
    (Scheme.ΓSpecIso S).inv ≫ (pullback.snd Y.toSpecΓ (Spec.map f)).appTop
  have hfg : f ≫ g = p.appTop := affinization_comp Y f
  refine ⟨Z, p, inferInstanceAs (IsFinite (pullback.fst _ _)),
    inferInstanceAs (Etale (pullback.fst _ _)),
    inferInstanceAs (Surjective (pullback.fst _ _)),
    Units.map g.hom.toMonoidHom (root_unit m u hm).unit, ?_⟩
  rw [← map_pow, ← hfg]
  apply Units.ext
  exact congrArg g.hom (root_pow m u)

end Kummer

variable {X : Scheme.{0}} (p : X ⟶ Spec (.of ℂ)) (m : ℕ) (hm : 0 < m)
  (U : X.Etale) (u : Γ(U.left, ⊤)ˣ)

include p hm

/-- Small étale root cover of any unit over a complex scheme. -/
theorem exists_root_cover :
    ∃ (V : X.Etale) (f : V ⟶ U), Surjective f.left ∧
      ∃ v : Γ(V.left, ⊤)ˣ, v ^ m = Units.map f.left.appTop.hom.toMonoidHom u := by
  let c : CommRingCat.of ℂ ⟶ Γ(U.left, ⊤) :=
    (Scheme.ΓSpecIso (.of ℂ)).inv ≫ (U.hom ≫ p).appTop
  have hinv : IsUnit (m : Γ(U.left, ⊤)) := by
    rw [← map_natCast c.hom]
    exact (isUnit_iff_ne_zero.mpr (show (m : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hm.ne')).map c.hom
  obtain ⟨Z, g, _, he, hs, v, hv⟩ := Kummer.exists_finite_cover U.left m hm hinv u
  have : Etale U.hom := U.prop
  let V : X.Etale := .mk (g ≫ U.hom)
  exact ⟨V, MorphismProperty.Over.homMk g rfl, hs, v, hv⟩

/-- Any sieve containing the arrows on which u admits an m-th root covers U. -/
theorem root_sieve_mem (S : Sieve U)
    (h : ∀ {V : X.Etale} (f : V ⟶ U) (v : Γ(V.left, ⊤)ˣ),
      v ^ m = Units.map f.left.appTop.hom.toMonoidHom u → S f) :
    S ∈ X.smallEtaleTopology U := by
  obtain ⟨V, f, hs, v, hv⟩ := exists_root_cover p m hm U u
  have hc : Sieve.ofArrows (fun _ : Unit ↦ V) (fun _ ↦ f) ∈ X.smallEtaleTopology U := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    simp [Set.range_eq_univ.mpr f.left.surjective, Set.iUnion_const]
  refine X.smallEtaleTopology.superset_covering ?_ hc
  rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  exact fun _ ↦ h f v hv

end HodgeConjecture.EtaleTate
