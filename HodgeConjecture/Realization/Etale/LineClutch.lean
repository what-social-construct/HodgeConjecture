/-
The proof of sections_pullback adapts Mathlib's
CategoryTheory/Sites/MayerVietorisSquare.lean.
Copyright (c) 2024 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in Mathlib's LICENSE.
-/
module

public import HodgeConjecture.Geometry.ProjectiveLineProperties
public import HodgeConjecture.Realization.Etale.PointVanishing
public import Mathlib.Analysis.Complex.Basic
public import HodgeConjecture.Realization.Etale.UnitsSheaf
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.CategoryTheory.Sites.MayerVietorisSquare
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# The étale clutching class on the projective line

The two affine charts and the actual Laurent overlap give a Mayer–Vietoris
sequence on the absolute étale site. We use the lifted free abelian sheaves
from `BigCohomology` and the chart-difference convention of Mathlib's
`GrothendieckTopology.MayerVietorisSquare`.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleLine

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
open EtaleCohomology

attribute [local instance] grothendieck

section MV

theorem freeSections_pull {U V : Scheme.{0}} (f : U ⟶ V) (F : SiteSheaf)
    (a : free.obj V ⟶ F) :
    freeSections U F (free.map f ≫ a) = F.obj.map f.op (freeSections V F a) := by
  let adj := (AddCommGrpCat.adj.whiskerRight Scheme.{0}ᵒᵖ).comp
    (sheafificationAdjunction Scheme.etaleTopology Ab.{1})
  erw [freeSections, Equiv.trans_apply, adj.homEquiv_naturality_left (uliftYoneda.{1}.map f)]
  exact (uliftYonedaEquiv_naturality (adj.homEquiv _ F a) f.op).symm

set_option backward.defeqAttrib.useBackward true in
theorem free_mono {U V : Scheme.{0}} (f : U ⟶ V) [Mono f] : Mono (free.map f) := by
  have m : Mono (uliftYoneda.{1}.map f) := by
    refine (NatTrans.mono_iff_mono_app _).2 fun W ↦ ?_
    rw [mono_iff_injective]
    exact fun x y h ↦ ULift.ext ((cancel_mono f).mp (congrArg ULift.down h))
  unfold free
  simp only [Functor.comp_map]
  apply Functor.map_mono

variable (S : Square Scheme.{0}) [Mono S.f₂₄] [Mono S.f₃₄] (pb : S.IsPullback)
  (cover : Sieve.ofTwoArrows S.f₂₄ S.f₃₄ ∈ Scheme.etaleTopology S.X₄)
include pb cover

private theorem sections_pullback (F : SiteSheaf) :
    (S.op.map F.obj).IsPullback := by
  apply Square.IsPullback.mk
  refine PullbackCone.IsLimit.mk _
    (fun s ↦ F.2.amalgamateOfArrows _ cover
      (fun j ↦ WalkingPair.casesOn j s.fst s.snd)
      (fun W ↦ by
        rintro (_ | _) (_ | _) a b fac
        · obtain rfl : a = b := by simpa only [← cancel_mono S.f₂₄] using fac
          rfl
        · obtain ⟨φ, rfl, rfl⟩ := PullbackCone.IsLimit.lift' pb.isLimit _ _ fac
          simpa using s.condition =≫ F.obj.map φ.op
        · obtain ⟨φ, rfl, rfl⟩ := PullbackCone.IsLimit.lift' pb.isLimit _ _ fac.symm
          simpa using s.condition.symm =≫ F.obj.map φ.op
        · obtain rfl : a = b := by simpa only [← cancel_mono S.f₃₄] using fac
          rfl)) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun s m hm₁ hm₂ ↦ ?_)
  · exact F.2.amalgamateOfArrows_map _ _ _ _ WalkingPair.left
  · exact F.2.amalgamateOfArrows_map _ _ _ _ WalkingPair.right
  · apply F.2.hom_ext_ofArrows _ cover
    rintro (_ | _)
    · rw [F.2.amalgamateOfArrows_map _ _ _ _ WalkingPair.left]
      exact hm₁
    · rw [F.2.amalgamateOfArrows_map _ _ _ _ WalkingPair.right]
      exact hm₂

theorem free_pushout : (S.map free).IsPushout := by
  rw [Square.isPushout_iff_op_map_yoneda_isPullback]
  intro F
  apply (Square.IsPullback.iff_of_equiv _ (S.op.map (F.obj ⋙ forget Ab.{1}))
    (freeSections _ F) (freeSections _ F) (freeSections _ F) (freeSections _ F)
    (by ext x; exact freeSections_pull _ _ _) (by ext x; exact freeSections_pull _ _ _)
    (by ext x; exact freeSections_pull _ _ _) (by ext x; exact freeSections_pull _ _ _)).2
  exact (sections_pullback S pb cover F).map (forget Ab.{1})

end MV

/-- Cover by the standard charts with overlap given by coordinate inversion. -/
def square : Square Scheme.{0} where
  f₁₂ := projectiveLinePuncturedChart ℂ
  f₁₃ := projectiveLineOverlapYInclusion ℂ
  f₂₄ := projectiveLineXChart ℂ
  f₃₄ := projectiveLineYChart ℂ
  fac := (projectiveLineOverlap_isPullback ℂ).w

theorem charts_cover : Sieve.ofTwoArrows square.f₂₄ square.f₃₄ ∈ Scheme.etaleTopology square.X₄ := by
  apply Scheme.zariskiTopology_le_etaleTopology
  apply Scheme.mem_grothendieckTopology_iff.mpr
  refine ⟨projectiveLineOpenCover ℂ, ?_⟩
  rintro _ _ ⟨⟨i⟩⟩
  cases i
  · exact Sieve.le_generate _ _ _ ⟨WalkingPair.left⟩
  · exact Sieve.le_generate _ _ _ ⟨WalkingPair.right⟩

/-- Resolution by the free sheaves of the charts and their Laurent overlap. -/
def charts : ShortComplex SiteSheaf where
  X₁ := free.obj (Spec (.of (LaurentPolynomial ℂ)))
  X₂ := free.obj (Spec (.of (Polynomial ℂ))) ⊞ free.obj (Spec (.of (Polynomial ℂ)))
  X₃ := free.obj (projectiveLine ℂ)
  f := biprod.lift (free.map (projectiveLinePuncturedChart ℂ))
    (-free.map (projectiveLineOverlapYInclusion ℂ))
  g := biprod.desc (free.map (projectiveLineXChart ℂ)) (free.map (projectiveLineYChart ℂ))
  zero := (square.map free).cokernelCofork.condition

theorem charts_shortExact : charts.ShortExact := by
  have : Mono square.f₂₄ := inferInstanceAs (Mono (projectiveLineXChart ℂ))
  have : Mono square.f₃₄ := inferInstanceAs (Mono (projectiveLineYChart ℂ))
  have hp : square.IsPullback := projectiveLineOverlap_isPullback ℂ
  have hx := charts.exact_and_epi_g_iff_g_is_cokernel.mpr
    ⟨(free_pushout square hp charts_cover).isColimitCokernelCofork⟩
  refine ShortComplex.ShortExact.mk' hx.1 ?_ hx.2
  have : Mono (charts.f ≫ biprod.fst) := by
    dsimp only [charts]
    rw [biprod.lift_fst]
    exact free_mono _
  exact mono_of_mono _ biprod.fst

abbrev Overlap := Spec (.of (LaurentPolynomial ℂ))
abbrev Chart := Spec (.of (Polynomial ℂ))

variable (F : SiteSheaf)

def freeSectionsAdd (U : Scheme.{0}) : (free.obj U ⟶ F) ≃+ F.obj.obj (op U) where
  toEquiv := freeSections U F
  map_add' a b := by
    change freeSections U F (a + b) = freeSections U F a + freeSections U F b
    have h := freeSections_comp (𝟙 (free.obj U)) (a + b)
    have ha := freeSections_comp (𝟙 (free.obj U)) a
    have hb := freeSections_comp (𝟙 (free.obj U)) b
    rw [Category.id_comp] at h ha hb
    rw [h, ha, hb]
    rfl

/-- Boundary of a transition function on the Laurent overlap. -/
def boundary : F.obj.obj (op Overlap) →+ H F 1 (projectiveLine ℂ) :=
  let e : (free.obj Overlap ⟶ F) ≃+ Ext.{1} (free.obj Overlap) F 0 := Ext.addEquiv₀.symm
  let g : F.obj.obj (op Overlap) →+ Ext.{1} charts.X₁ F 0 :=
    e.toAddMonoidHom.comp (freeSectionsAdd F Overlap).symm.toAddMonoidHom
  (charts_shortExact.extClass.precomp F (add_zero 1)).comp g

theorem boundary_apply (a : F.obj.obj (op Overlap)) :
    boundary F a =
      charts_shortExact.extClass.comp (Ext.mk₀ ((freeSections Overlap F).symm a)) (add_zero 1) :=
  rfl

theorem boundary_zero (a : F.obj.obj (op Overlap)) (h : boundary F a = 0) :
    ∃ x y : F.obj.obj (op Chart),
      F.obj.map (projectiveLinePuncturedChart ℂ).op x -
        F.obj.map (projectiveLineOverlapYInclusion ℂ).op y = a := by
  rw [boundary_apply] at h
  obtain ⟨w, hw⟩ := Ext.contravariant_sequence_exact₁ charts_shortExact F
    (Ext.mk₀ ((freeSections Overlap F).symm a)) (add_zero 1) h
  obtain ⟨b, rfl⟩ := Ext.addEquiv₀.symm.surjective w
  change (Ext.mk₀ charts.f).comp (Ext.mk₀ b) _ = Ext.mk₀ _ at hw
  rw [Ext.mk₀_comp_mk₀] at hw
  have hm := (Ext.mk₀_bijective _ _).injective hw
  refine ⟨freeSections _ _ (biprod.inl ≫ b), freeSections _ _ (biprod.inr ≫ b), ?_⟩
  rw [← freeSections_pull, ← freeSections_pull]
  have hb : charts.f ≫ b = free.map (projectiveLinePuncturedChart ℂ) ≫ biprod.inl ≫ b -
      free.map (projectiveLineOverlapYInclusion ℂ) ≫ biprod.inr ≫ b := by
    dsimp only [charts]
    rw [biprod.lift_eq, Preadditive.add_comp, Preadditive.neg_comp, Preadditive.neg_comp,
      Category.assoc, Category.assoc, sub_eq_add_neg]
  rw [← show ∀ (a b : free.obj Overlap ⟶ F), freeSections Overlap F (a - b) =
    freeSections Overlap F a - freeSections Overlap F b from map_sub (freeSectionsAdd F Overlap),
    ← hb, hm, Equiv.apply_symm_apply]

theorem divisor_of_boundary (a : F.obj.obj (op Overlap)) (n k : ℕ)
    (ht : ∀ z : Ext.{1} charts.X₂ F 1, n • z = 0 → z = 0)
    (z : H F 1 (projectiveLine ℂ)) (h : n • z = k • boundary F a) :
    ∃ b, boundary F (n • b - k • a) = 0 := by
  let t := (Ext.mk₀ charts.g).precomp F (zero_add 1)
  have hz : t z = 0 := ht _ (by
    rw [← map_nsmul, h, map_nsmul]
    have : t (boundary F a) = 0 :=
      charts_shortExact.comp_extClass_assoc (Ext.mk₀ ((freeSections Overlap F).symm a)) (add_zero 1)
    rw [this, smul_zero])
  obtain ⟨w, hw⟩ := Ext.contravariant_sequence_exact₃ charts_shortExact F z hz (n₀ := 0) (add_zero 1)
  obtain ⟨u,rfl⟩ := Ext.addEquiv₀.symm.surjective w
  refine ⟨freeSections _ F u, ?_⟩
  have hb : boundary F (freeSections _ F u) = z := by
    rw [boundary_apply, Equiv.symm_apply_apply]
    exact hw
  rw [map_sub, map_nsmul, map_nsmul, hb, h, sub_self]

open EtaleTate

/-- Evaluate on an affine chart, undoing sheafification, the universe lift and ΓSpec. -/
def affineUnits (R : CommRingCat.{0}) :
    bigUnits.obj.obj (op (Spec R)) ≃+ Additive Rˣ :=
  (((sheafToPresheaf _ _).mapIso bigUnitsIso).app (op (Spec R))).addCommGroupIsoToAddEquiv.trans
    (AddEquiv.ulift.trans
      (Units.mapEquiv (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.toMulEquiv).toAdditive)

theorem affineUnits_specMap {R S : CommRingCat.{0}} (f : R ⟶ S)
    (a : bigUnits.obj.obj (op (Spec R))) :
    (affineUnits S (bigUnits.obj.map (Spec.map f).op a)).toMul.val =
      f (affineUnits R a).toMul.val := by
  let e := bigUnitsIso.hom.hom
  change (Scheme.ΓSpecIso S).hom (e.app _ (bigUnits.obj.map (Spec.map f).op a)).down.toMul.val =
    f ((Scheme.ΓSpecIso R).hom (e.app _ a).down.toMul.val)
  erw [← AddCommGrpCat.comp_apply, e.naturality, AddCommGrpCat.comp_apply]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_naturality f))
    (e.app _ a).down.toMul.val

/-- Laurent transition from the second chart to the first, equal to x. -/
def coordinate : bigUnits.obj.obj (op Overlap) :=
  (affineUnits (.of (LaurentPolynomial ℂ))).symm
    (Additive.ofMul (LaurentPolynomial.isUnit_T 1).unit)

/-- The class clutched by the coordinate x, in the X-minus-Y convention. -/
def hyperplane : H bigUnits 1 (projectiveLine ℂ) := boundary bigUnits coordinate

open LaurentPolynomial

/-- Clearing a monomial denominator reduces divisibility to polynomial degree. -/
theorem dvd_of_laurent {n k : ℕ} {p : LaurentPolynomial ℂ} {c : ℂ}
    (hc : c ≠ 0) (h : p ^ n = C c * T k) : n ∣ k := by
  obtain ⟨m, f, hf⟩ := exists_T_pow p
  have he : f ^ n = Polynomial.X ^ (k + n * m) * Polynomial.C c := by
    apply Polynomial.toLaurent_injective
    rw [map_pow, hf, mul_pow, h, T_pow, mul_assoc, ← T_add, map_mul, Polynomial.toLaurent_C,
      Polynomial.toLaurent_X_pow, Nat.cast_add, Nat.cast_mul, mul_comm]
  have hd := congrArg Polynomial.natDegree he
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul_C hc, Polynomial.natDegree_X_pow] at hd
  exact (Nat.dvd_add_left (dvd_mul_right n m)).mp ⟨_,hd.symm⟩


/-- Read the overlap unit as a Laurent polynomial. -/
def value (a : bigUnits.obj.obj (op Overlap)) : LaurentPolynomial ℂ :=
  (affineUnits (.of (LaurentPolynomial ℂ)) a).toMul.val

theorem value_add (a b : bigUnits.obj.obj (op Overlap)) :
    value (a + b) = value a * value b := by
  rw [value, map_add, toMul_add]
  rfl

theorem value_nsmul (a : bigUnits.obj.obj (op Overlap)) (n : ℕ) :
    value (n • a) = value a ^ n := by
  rw [value, map_nsmul, toMul_nsmul]
  rfl

theorem value_coordinate : value coordinate = T 1 := by
  rw [value, coordinate, AddEquiv.apply_symm_apply]
  rfl

theorem value_first (a : bigUnits.obj.obj (op Chart)) :
    ∃ c : ℂ, c ≠ 0 ∧ value (bigUnits.obj.map (projectiveLinePuncturedChart ℂ).op a) = C c := by
  let u : (Polynomial ℂ)ˣ := (affineUnits (.of (Polynomial ℂ)) a).toMul
  obtain ⟨c,hc,h⟩ := Polynomial.isUnit_iff.mp u.isUnit
  refine ⟨c,hc.ne_zero,?_⟩
  exact (affineUnits_specMap (CommRingCat.ofHom (Polynomial.toLaurent (R := ℂ))) a).trans
    ((congrArg Polynomial.toLaurent h.symm).trans (Polynomial.toLaurent_C c))

private theorem inversion :
    (projectiveLineInversionIso ℂ).hom =
      Spec.map (CommRingCat.ofHom (invert (R := ℂ)).toRingEquiv.toRingHom) := rfl

theorem value_second (a : bigUnits.obj.obj (op Chart)) :
    ∃ c : ℂ, c ≠ 0 ∧ value (bigUnits.obj.map (projectiveLineOverlapYInclusion ℂ).op a) = C c := by
  obtain ⟨c,hc,h⟩ := value_first a
  refine ⟨c,hc,?_⟩
  rw [projectiveLineOverlapYInclusion, inversion, op_comp, Functor.map_comp, AddCommGrpCat.comp_apply]
  exact (affineUnits_specMap (CommRingCat.ofHom (invert (R := ℂ)).toRingEquiv.toRingHom)
    (bigUnits.obj.map (projectiveLinePuncturedChart ℂ).op a)).trans
    ((congrArg LaurentPolynomial.invert h).trans (LaurentPolynomial.invert_C c))

theorem value_boundary_zero {a : bigUnits.obj.obj (op Overlap)}
    (h : boundary bigUnits a = 0) : ∃ c : ℂ, c ≠ 0 ∧ value a = C c := by
  obtain ⟨x,y,rfl⟩ := boundary_zero bigUnits a h
  obtain ⟨c,hc,hx⟩ := value_first x
  obtain ⟨d,hd,hy⟩ := value_second (-y)
  refine ⟨c*d, mul_ne_zero hc hd, ?_⟩
  rw [sub_eq_add_neg, ← map_neg, value_add, hx, hy, map_mul]


/-- The coordinate class has infinite order even before any calculation
of the cohomology of the charts. -/
theorem nsmul_hyperplane_eq_zero_iff (k : ℕ) : k • hyperplane = 0 ↔ k = 0 := by
  constructor
  · intro h
    have hb : boundary bigUnits (k • coordinate) = 0 := by
      rw [map_nsmul]
      exact h
    obtain ⟨c, hc, hv⟩ := value_boundary_zero hb
    rw [value_nsmul, value_coordinate, T_pow, mul_one] at hv
    have hd := congrArg LaurentPolynomial.degree hv
    rw [degree_T, degree_C hc] at hd
    exact_mod_cast hd
  · rintro rfl
    exact zero_smul _ _

theorem hyperplane_ne_zero : hyperplane ≠ 0 := by
  simpa only [one_smul] using (mt (nsmul_hyperplane_eq_zero_iff 1).mp one_ne_zero)

/-- Torsion-freeness for the two copies of the affine chart. -/
theorem charts_torsion {n : ℕ} (ht : ∀ z : H F 1 Chart, n • z = 0 → z = 0)
    (z : Ext.{1} charts.X₂ F 1) (h : n • z = 0) : z = 0 := by
  let e : Ext.{1} charts.X₂ F 1 ≃+ H F 1 Chart × H F 1 Chart := Ext.biprodAddEquiv
  have hz : n • e z = 0 := by rw [← map_nsmul, h, map_zero]
  apply e.injective
  rw [map_zero]
  exact Prod.ext (ht _ (congrArg Prod.fst hz)) (ht _ (congrArg Prod.snd hz))

/-- Primitivity of the coordinate class modulo n. Torsion-freeness on the
affine line at n is sufficient. -/
theorem dvd_of_nsmul_hyperplane (n k : ℕ) (ht : ∀ z : H bigUnits 1 Chart, n • z = 0 → z = 0)
    (z : H bigUnits 1 (projectiveLine ℂ)) (h : n • z = k • hyperplane) : n ∣ k := by
  obtain ⟨b,hb⟩ := divisor_of_boundary bigUnits coordinate n k (charts_torsion bigUnits ht) z h
  obtain ⟨c,hc,hv⟩ := value_boundary_zero hb
  apply dvd_of_laurent (p := value b) hc
  calc
    value b ^ n = value (n • b) := (value_nsmul b n).symm
    _ = value (n • b - k • coordinate + k • coordinate) := by rw [sub_add_cancel]
    _ = C c * T k := by rw [value_add, hv, value_nsmul, value_coordinate, T_pow, mul_one]

end HodgeConjecture.EtaleLine
