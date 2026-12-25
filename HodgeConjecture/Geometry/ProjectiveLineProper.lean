module

public import HodgeConjecture.Geometry.ProjectiveLineProperties
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Properness of the two-chart projective line

Over a valuation ring, a parameter or its inverse extends. The overlap
pullback identifies the two extensions whenever both are defined.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ProjectiveLineProper

open AlgebraicGeometry CategoryTheory LaurentPolynomial

universe u

variable {k R K : Type u} [Field k] [CommRing R] [CommRing K]

private abbrev chart (k : Type u) [Field k] (b : Bool) :
    Spec (.of (Polynomial k)) ⟶ projectiveLine k :=
  if b then projectiveLineYChart k else projectiveLineXChart k

private def param (φ : k →+* R) (x : R) (b : Bool) : Spec (.of R) ⟶ projectiveLine k :=
  Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom φ x)) ≫ chart k b

private theorem param_over (φ : k →+* R) (x : R) (b : Bool) :
    param φ x b ≫ (projectiveLine k ↘ Spec (.of k)) = Spec.map (CommRingCat.ofHom φ) := by
  have hc : chart k b ≫ (projectiveLine k ↘ Spec (.of k)) =
      projectiveLineAffineStructureMorphism k := by
    cases b
    · exact projectiveLineXChart_comp_structureMorphism k
    · exact projectiveLineYChart_comp_structureMorphism k
  rw [param, Category.assoc, hc, projectiveLineAffineStructureMorphism, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change Polynomial.eval₂ φ x (Polynomial.C c) = φ c
  rw [Polynomial.eval₂_C]

private theorem param_map (ψ : R →+* K) (φ : k →+* R) (x : R) (b : Bool) :
    Spec.map (CommRingCat.ofHom ψ) ≫ param φ x b = param (ψ.comp φ) (ψ x) b := by
  rw [param, param, ← Category.assoc, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  change ψ.comp (Polynomial.eval₂RingHom φ x) = Polynomial.eval₂RingHom (ψ.comp φ) (ψ x)
  apply Polynomial.ringHom_ext
  · intro c
    simp
  · simp

private theorem param_exists [IsLocalRing R] (φ : k →+* R)
    (f : Spec (.of R) ⟶ projectiveLine k)
    (h : f ≫ (projectiveLine k ↘ Spec (.of k)) = Spec.map (CommRingCat.ofHom φ)) :
    ∃ (x : R) (b : Bool), f = param φ x b := by
  have hh : ∃ b, f (IsLocalRing.closedPoint R) ∈ Set.range (chart k b) := by
    rcases projectiveLine_charts_cover k (f (IsLocalRing.closedPoint R)) with hx | hy
    · exact ⟨false,hx⟩
    · exact ⟨true,hy⟩
  obtain ⟨b,hb⟩ := hh
  let _ : IsOpenImmersion (chart k b) := by
    cases b
    · exact inferInstanceAs (IsOpenImmersion (projectiveLineXChart k))
    · exact inferInstanceAs (IsOpenImmersion (projectiveLineYChart k))
  have hr : Set.range f ⊆ Set.range (chart k b) := by
    rintro _ ⟨z,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint z).map f.continuous).mem_open
      (chart k b).isOpenEmbedding.isOpen_range hb
  let l := IsOpenImmersion.lift (chart k b) f hr
  let g := (Spec.preimage l).hom
  have hg : Spec.map (CommRingCat.ofHom g) ≫ chart k b = f := by
    change Spec.map (Spec.preimage l) ≫ _ = _
    rw [Spec.map_preimage]
    exact IsOpenImmersion.lift_fac _ _ hr
  have hc : chart k b ≫ (projectiveLine k ↘ Spec (.of k)) =
      projectiveLineAffineStructureMorphism k := by
    cases b
    · exact projectiveLineXChart_comp_structureMorphism k
    · exact projectiveLineYChart_comp_structureMorphism k
  rw [← hg, Category.assoc, hc, projectiveLineAffineStructureMorphism, ← Spec.map_comp] at h
  have he : g = Polynomial.eval₂RingHom φ (g Polynomial.X) := by
    apply Polynomial.ringHom_ext
    · intro c
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) c
    · simp
  refine ⟨g Polynomial.X,b,?_⟩
  unfold param
  rw [← he]
  exact hg.symm

private theorem inversion (k : Type u) [Field k] :
    (projectiveLineInversionIso k).hom =
      Spec.map (CommRingCat.ofHom (invert (R := k)).toRingEquiv.toRingHom) := rfl

private theorem param_inv (φ : k →+* R) (x y : R) (h : x * y = 1) :
    param φ x false = param φ y true := by
  let u : Rˣ := ⟨x,y,h,(mul_comm _ _).trans h⟩
  let e := Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ φ u))
  have he : e ≫ projectiveLinePuncturedChart k =
      Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom φ x)) := by
    unfold e projectiveLinePuncturedChart
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext (fun p ↦ LaurentPolynomial.eval₂_toLaurent φ u p)
  have he' : e ≫ (projectiveLineInversionIso k).hom ≫ projectiveLinePuncturedChart k =
      Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom φ y)) := by
    unfold e projectiveLinePuncturedChart
    rw [inversion, ← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro c
      change LaurentPolynomial.eval₂ φ u (invert (Polynomial.toLaurent (Polynomial.C c))) = _
      rw [Polynomial.toLaurent_C, invert_C, eval₂_C]
      exact (Polynomial.eval₂_C (a := c) φ y).symm
    · change LaurentPolynomial.eval₂ φ u (invert (Polynomial.toLaurent Polynomial.X)) = _
      rw [Polynomial.toLaurent_X, invert_T, eval₂_T, zpow_neg, zpow_one]
      exact (Polynomial.eval₂_X _ _).symm
  unfold param
  rw [← he, ← he', Category.assoc, Category.assoc]
  exact congrArg (e ≫ ·) (projectiveLineOverlap_isPullback k).w

private theorem prod_eq (φ : k →+* R) (x y : R) (h : param φ x false = param φ y true) :
    x * y = 1 := by
  let a (z : R) := Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom φ z))
  let sq := projectiveLineOverlap_isPullback k
  let l := sq.lift (a x) (a y) h
  let g := (Spec.preimage l).hom
  have h₁ : g (T 1) = x := by
    have hh : l ≫ projectiveLinePuncturedChart k = a x := sq.lift_fst _ _ h
    have h' := congrArg Spec.preimage hh
    unfold a projectiveLinePuncturedChart at h'
    rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map] at h'
    have he := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h') Polynomial.X
    change g (Polynomial.toLaurent Polynomial.X) = Polynomial.eval₂ φ x Polynomial.X at he
    rwa [Polynomial.toLaurent_X, Polynomial.eval₂_X] at he
  have h₂ : g (T (-1)) = y := by
    have hh : l ≫ (projectiveLineInversionIso k).hom ≫ projectiveLinePuncturedChart k = a y :=
      sq.lift_snd _ _ h
    have h' := congrArg Spec.preimage hh
    unfold a projectiveLinePuncturedChart at h'
    rw [inversion, Spec.preimage_comp, Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map, Spec.preimage_map] at h'
    have he := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h') Polynomial.X
    change g (invert (Polynomial.toLaurent Polynomial.X)) = Polynomial.eval₂ φ y Polynomial.X at he
    rwa [Polynomial.toLaurent_X, invert_T, Polynomial.eval₂_X] at he
  rw [← h₁, ← h₂, ← map_mul, ← T_add, add_neg_cancel, T_zero, map_one]

private theorem param_inj (φ : k →+* R) {x y : R} (b : Bool)
    (h : param φ x b = param φ y b) : x = y := by
  let _ : Mono (chart k b) := by
    cases b
    · exact inferInstanceAs (Mono (projectiveLineXChart k))
    · exact inferInstanceAs (Mono (projectiveLineYChart k))
  unfold param at h
  have he := Spec.map_injective ((cancel_mono (chart k b)).mp h)
  have he' := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) Polynomial.X
  change Polynomial.eval₂ φ x Polynomial.X = Polynomial.eval₂ φ y Polynomial.X at he'
  simpa using he'

private theorem param_descend (φ : k →+* R) (ψ : R →+* K) (hψ : Function.Injective ψ)
    {x y : R} {b c : Bool} (h : param (ψ.comp φ) (ψ x) b = param (ψ.comp φ) (ψ y) c) :
    param φ x b = param φ y c := by
  have hh {a b : R} (he : param (ψ.comp φ) (ψ a) false = param (ψ.comp φ) (ψ b) true) :
      param φ a false = param φ b true := by
    apply param_inv
    apply hψ
    rw [map_mul, map_one]
    exact prod_eq _ _ _ he
  cases b <;> cases c
  · rw [hψ (param_inj _ _ h)]
  · exact hh h
  · exact (hh h.symm).symm
  · rw [hψ (param_inj _ _ h)]

private theorem lift_exists (k : Type u) [Field k]
    (S : ValuativeCommSq (projectiveLine k ↘ Spec (.of k))) :
    S.commSq.HasLift := by
  let φ := (Spec.preimage S.i₂).hom
  let ψ := algebraMap S.R S.K
  have hf : Spec.map (CommRingCat.ofHom φ) = S.i₂ := Spec.map_preimage S.i₂
  have hc : S.i₁ ≫ (projectiveLine k ↘ Spec (.of k)) =
      Spec.map (CommRingCat.ofHom (ψ.comp φ)) := by
    rw [S.commSq.w, ← hf, ← Spec.map_comp]
    rfl
  obtain ⟨x,b,h⟩ := param_exists _ _ hc
  have lift (z : S.R) (c : Bool) (he : param (ψ.comp φ) (ψ z) c = param (ψ.comp φ) x b) :
      S.commSq.HasLift := by
    refine CommSq.HasLift.mk' ⟨param φ z c, ?_, ?_⟩
    · rw [param_map, h]
      exact he
    · rw [param_over, hf]
  by_cases hx : x = 0
  · exact lift 0 b (by rw [map_zero, hx])
  obtain (⟨z, hz⟩ | ⟨z, hz⟩) := ValuationRing.isInteger_or_isInteger S.R x
  · exact lift z b (by rw [show ψ z = x from hz])
  · apply lift z (!b)
    rw [show ψ z = x⁻¹ from hz]
    cases b
    · exact (param_inv _ _ _ (mul_inv_cancel₀ hx)).symm
    · exact param_inv _ _ _ (inv_mul_cancel₀ hx)

private theorem lift_unique (k : Type u) [Field k]
    (S : ValuativeCommSq (projectiveLine k ↘ Spec (.of k))) :
    Subsingleton S.commSq.LiftStruct := by
  let φ := (Spec.preimage S.i₂).hom
  have hf : Spec.map (CommRingCat.ofHom φ) = S.i₂ := Spec.map_preimage S.i₂
  constructor
  rintro ⟨l,hl,hl'⟩ ⟨m,hm,hm'⟩
  obtain ⟨x,b,hx⟩ := param_exists φ l (hl'.trans hf.symm)
  obtain ⟨y,c,hy⟩ := param_exists φ m (hm'.trans hf.symm)
  have he := hl.trans hm.symm
  rw [hx, hy, param_map, param_map] at he
  have h : l = m := by
    rw [hx,hy]
    exact param_descend _ _ (IsFractionRing.injective S.R S.K) he
  subst h
  rfl

/-- The glued projective line satisfies the valuative criterion over a field. -/
instance projectiveLine_isProper (k : Type u) [Field k] :
    IsProper (projectiveLine k ↘ Spec (.of k)) :=
  IsProper.of_valuativeCriterion _ (ValuativeCriterion.iff.mpr ⟨lift_exists k, lift_unique k⟩)

end HodgeConjecture.ProjectiveLineProper
