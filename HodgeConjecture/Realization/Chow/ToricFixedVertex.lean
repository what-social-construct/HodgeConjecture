module

public import HodgeConjecture.Realization.Chow.ToricPairStabilizer
public import HodgeConjecture.Geometry.DiagonalVertexRelabel
import Mathlib.Tactic.NormNum

/-!
# Scheme-theoretic rigidity of the simultaneous flip locus

In the chart X_ab ≠ 0 the two endpoint flips alone force every map
to factor through the rational vertex (a,b). The computation takes
place on global sections of the test scheme, including its nilpotents.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ToricResidualExclusion

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MonomialChart
open ProjectiveToric DiagonalWeights DiagonalToric AddMonoidAlgebra

variable {Y : Scheme.{0}}

set_option maxHeartbeats 600000 in
/-- In a chart with a negated denominator a fixed numerator has zero
ratio on the whole fixed test scheme. -/
private theorem ratio_zero {A σ : Type} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜] (htwo : IsUnit (2 : A))
    (g : 𝒜 →+*ᵍ 𝒜)
    (hg : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒜).map g)
    {x z : A} (hx : x ∈ 𝒜 1) (hz : z ∈ 𝒜 1) (hn : g x = -x) (he : g z = z)
    (t : Y ⟶ Spec (.of (Away 𝒜 x)))
    (hf : (t ≫ Proj.awayι 𝒜 x hx Nat.zero_lt_one) ≫ Proj.map g hg =
      t ≫ Proj.awayι 𝒜 x hx Nat.zero_lt_one) :
    ((Scheme.ΓSpecIso (.of (Away 𝒜 x))).inv ≫ t.appTop).hom
      (dehomogenize 𝒜 hx z) = 0 := by
  have hu : (-1 : A) ∈ 𝒜 0 := neg_mem (SetLike.one_mem_graded 𝒜)
  have hx' : x = g x * (-1) := by rw [hn, mul_neg_one, neg_neg]
  let a := (awayMap 𝒜 hu hx').comp (Away.map g x)
  let ι := Proj.awayι 𝒜 x hx Nat.zero_lt_one
  have hh : Spec.map (CommRingCat.ofHom (awayMap 𝒜 hu hx')) ≫
      Proj.awayι 𝒜 (g x) (g.2 hx) Nat.zero_lt_one = ι :=
    Proj.SpecMap_awayMap_awayι 𝒜 (g.2 hx) Nat.zero_lt_one hu hx'
  have hs : Spec.map (CommRingCat.ofHom a) ≫ ι = ι ≫ Proj.map g hg := by
    conv_rhs => rw [← hh, Category.assoc, Proj.awayι_comp_map g hg Nat.zero_lt_one x hx,
      ← Category.assoc, ← Spec.map_comp]
    rfl
  have ht : t ≫ Spec.map (CommRingCat.ofHom a) = t := by
    apply (cancel_mono ι).mp
    rw [Category.assoc, hs, ← Category.assoc]
    exact hf
  let φ := ((Scheme.ΓSpecIso (.of (Away 𝒜 x))).inv ≫ t.appTop).hom
  have ha : a (dehomogenize 𝒜 hx z) = -(dehomogenize 𝒜 hx z) := by
    unfold a
    conv_lhs => rw [RingHom.comp_apply, dehomogenize_of_mem 𝒜 hx hz, Away.map_mk, awayMap_mk]
    have h : g z * (-1) ^ (1 : ℕ) = -z := by rw [he, pow_one, mul_neg_one]
    have hm : g z * (-1) ^ (1 : ℕ) ∈ 𝒜 1 := by rw [h]; exact neg_mem hz
    exact (dehomogenize_of_mem 𝒜 hx hm).symm.trans
      ((congrArg (dehomogenize 𝒜 hx) h).trans (map_neg _ _))
  have h := (AffineFixedLocus.differenceIdeal_le_ker_iff a φ).mp
    ((AffineFixedLocus.fixed_iff_killed a t).mp ht) (dehomogenize 𝒜 hx z)
  rw [ha, map_neg] at h
  have h₂ := (htwo.map (dehomogenize 𝒜 hx)).map φ
  simp only [← one_add_one_eq_two, map_add, map_one] at h₂
  apply h₂.mul_right_inj.mp
  rw [mul_zero, one_add_one_eq_two, two_mul, ← neg_eq_iff_add_eq_zero]
  exact h

variable {I : Type} [DecidableEq I] {a b : I}

private theorem ext_entries {R : Type} [CommRing R] {φ ψ : DiagonalToric.Ring ℚ I →+* R}
    (h : ∀ i j, φ (entry ℚ i j) = ψ (entry ℚ i j)) : φ = ψ := by
  let e := (MvPolynomial.aeval (coordinate (weight (I := I)) ℚ) :
    MvPolynomial (I × I) ℚ →ₐ[ℚ] DiagonalToric.Ring ℚ I)
  have he : φ.comp e.toRingHom = ψ.comp e.toRingHom := by
    apply MvPolynomial.ringHom_ext' (Subsingleton.elim _ _)
    rintro ⟨i,j⟩
    change φ (e _) = ψ (e _)
    simp only [e, MvPolynomial.aeval_X]
    exact h i j
  apply RingHom.ext
  intro x
  obtain ⟨p, rfl⟩ := coordinates_surjective weight ℚ x
  exact DFunLike.congr_fun he p

private abbrev chartInclusion (a b : I) :=
  Proj.awayι (grades ℚ I) (entry ℚ a b) (entry_mem ℚ a b) Nat.zero_lt_one

private def chartRead (a b : I) (t : Y ⟶ Spec (.of (Away (grades ℚ I) (entry ℚ a b)))) :=
  ((Scheme.ΓSpecIso (.of (Away (grades ℚ I) (entry ℚ a b)))).inv ≫ t.appTop).hom.comp
    (dehomogenize (grades ℚ I) (entry_mem ℚ a b))

private theorem endpoint_zero (hab : a ≠ b)
    (t : Y ⟶ Spec (.of (Away (grades ℚ I) (entry ℚ a b))))
    {k : I} (hk : k = a ∨ k = b)
    (ht : (t ≫ chartInclusion a b) ≫ flipAction k = t ≫ chartInclusion a b)
    {i j : I} (hi : k ≠ i) (hj : k ≠ j) : chartRead a b t (entry ℚ i j) = 0 := by
  let χ := (flipCharacter k).comp (exponent I).toMultiplicative
  let g := MonomialAction.gradedMap (degree weight) (RingHom.id ℚ) χ
  have he : g (entry ℚ i j) = entry ℚ i j := by
    rw [entry, coordinate, MonomialAction.gradedMap_single, map_one, one_mul]
    change single _ (↑((-1 : ℚˣ) ^ (weight (i,j) k)) : ℚ) = _
    simp [weight, hi, hj]
  have hn : g (entry ℚ a b) = -entry ℚ a b := by
    rw [entry, coordinate, MonomialAction.gradedMap_single, map_one, one_mul]
    change single _ (↑((-1 : ℚˣ) ^ (weight (a,b) k)) : ℚ) = _
    rcases hk with rfl | rfl <;> simp [weight, hab, hab.symm]
  have htwo : IsUnit (2 : DiagonalToric.Ring ℚ I) := by
    simpa only [← one_add_one_eq_two, map_add, map_one] using
      (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0)).map
        (algebraMap ℚ (DiagonalToric.Ring ℚ I))
  exact ratio_zero htwo g (MonomialAction.irrelevant_le _ _ _)
    (entry_mem ℚ a b) (entry_mem ℚ i j) hn he t ht

private theorem fixed_entries (hab : a ≠ b)
    (t : Y ⟶ Spec (.of (Away (grades ℚ I) (entry ℚ a b))))
    (ha : (t ≫ chartInclusion a b) ≫ flipAction a = t ≫ chartInclusion a b)
    (hb : (t ≫ chartInclusion a b) ≫ flipAction b = t ≫ chartInclusion a b)
    (i j : I) :
    chartRead a b t (entry ℚ i j) = if i = a ∧ j = b then 1 else 0 := by
  have hone : chartRead a b t (entry ℚ a b) = 1 := by
    rw [chartRead, RingHom.comp_apply, dehomogenize_self, map_one]
  have h := congrArg (chartRead a b t) (rectangle ℚ a b i j)
  rw [map_mul, hone, one_mul, map_mul] at h
  split
  · next he => rw [he.1, he.2, hone]
  · next he =>
      rw [h]
      by_cases hi : a = i
      · have hj : b ≠ j := fun h' ↦ he ⟨hi.symm, h'.symm⟩
        rw [endpoint_zero hab t (.inr rfl) hb hab.symm hj, zero_mul]
      · rw [endpoint_zero hab t (.inl rfl) ha hi hab, mul_zero]

private theorem fixed_chart_unique (hab : a ≠ b)
    (f g : Y ⟶ variety ℚ I)
    (hf : ∀ y, supported ℚ (f y) a b) (hg : ∀ y, supported ℚ (g y) a b)
    (fa : f ≫ flipAction a = f) (fb : f ≫ flipAction b = f)
    (ga : g ≫ flipAction a = g) (gb : g ≫ flipAction b = g) : f = g := by
  have lift (m : Y ⟶ variety ℚ I) (hm : ∀ y, supported ℚ (m y) a b) :
      ∃ t, t ≫ chartInclusion a b = m := by
    have h : Set.range m ⊆ (chartInclusion a b).opensRange.carrier := by
      unfold chartInclusion
      rw [Proj.opensRange_awayι]
      rintro _ ⟨y, rfl⟩
      exact hm y
    exact ⟨IsOpenImmersion.lift _ m h, IsOpenImmersion.lift_fac _ _ h⟩
  obtain ⟨t, rfl⟩ := lift f hf
  obtain ⟨u, rfl⟩ := lift g hg
  have he : chartRead a b t = chartRead a b u := by
    apply ext_entries
    intro i j
    rw [fixed_entries hab t fa fb, fixed_entries hab u ga gb]
  suffices t = u by rw [this]
  apply ext_to_Spec
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  obtain ⟨x, rfl⟩ := dehomogenize_surjective (grades ℚ I) (entry_mem ℚ a b) z
  exact DFunLike.congr_fun he x

/-- On X_ab ≠ 0, the endpoint equations represent the single rational
vertex. The parameter scheme may be empty, disconnected or nonreduced. -/
theorem fixed_on_chart_iff_vertex (hab : a ≠ b) (f : Y ⟶ variety ℚ I)
    (h : ∀ y, supported ℚ (f y) a b) :
    (f ≫ flipAction a = f ∧ f ≫ flipAction b = f) ↔
      f = (f ≫ structureMap weight ℚ) ≫ vertex ℚ hab := by
  constructor
  · rintro ⟨ha, hb⟩
    refine fixed_chart_unique hab _ _ h (fun y ↦ supported_vertex ℚ hab _) ha hb ?_ ?_
    · rw [Category.assoc, flipAction, vertex_act]
    · rw [Category.assoc, flipAction, vertex_act]
  · intro he
    have hf (t : I) : f ≫ flipAction t = f := by
      conv_lhs => rw [he]
      rw [Category.assoc, flipAction, vertex_act]
      exact he.symm
    exact ⟨hf a, hf b⟩

variable [Fintype I]

/-- A family fixed by every flip on a connected scheme is a unique
ordered vertex, as a scheme morphism. -/
theorem fixed_iff_unique_vertex [ConnectedSpace Y] [Nontrivial I] (f : Y ⟶ variety ℚ I) :
    (∀ t, f ≫ flipAction t = f) ↔
      ∃! e : {p : I × I // p.1 ≠ p.2},
        f = (f ≫ structureMap weight ℚ) ≫ vertex ℚ e.property := by
  constructor
  · intro hf
    obtain ⟨i, j, hij, hu⟩ := one_arrow_on_closure f hf
    have hall (y : Y) : supported ℚ (f y) i j := by
      obtain ⟨a, b, hab⟩ := exists_supported ℚ (f y)
      obtain ⟨rfl, rfl⟩ := hu _ (subset_closure (Set.mem_range_self y)) a b hab
      exact hab
    refine ⟨⟨(i,j), hij⟩, (fixed_on_chart_iff_vertex hij f hall).mp ⟨hf i, hf j⟩, ?_⟩
    rintro ⟨⟨a,b⟩, hab⟩ he
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    have h' : supported ℚ (f y) a b := by
      rw [he]
      exact supported_vertex ℚ hab _
    obtain ⟨ha,hb⟩ := hu _ (subset_closure (Set.mem_range_self y)) a b h'
    exact Subtype.ext (Prod.ext ha hb)
  · rintro ⟨e, he, _⟩ t
    conv_lhs => rw [he]
    rw [Category.assoc, flipAction, vertex_act]
    exact he.symm

open CategoryTheory.Limits

/-- A family of points of the simultaneous fixed locus over the given base map. -/
abbrev FixedFamily (I : Type) [DecidableEq I] [Fintype I] (p : Y ⟶ Spec (.of ℚ)) :=
  {f : Y ⟶ variety ℚ I // f ≫ structureMap weight ℚ = p ∧ ∀ i, f ≫ flipAction i = f}

variable (p : Y ⟶ Spec (.of ℚ))

private theorem glue_vertices (s : LocallyConstant Y {e : I × I // e.1 ≠ e.2}) :
    ∃ f : FixedFamily I p,
      (∀ y, supported ℚ (f.val y) (s y).val.1 (s y).val.2) ∧
      (∀ g : FixedFamily I p, (∀ y, supported ℚ (g.val y) (s y).val.1 (s y).val.2) → g = f) ∧
      ∀ χ : Multiplicative (DiagonalToric.Lattice I) →* ℚˣ,
        f.val ≫ MonomialAction.act (degree weight) (χ.comp (exponent I).toMultiplicative) = f.val := by
  let U (e : {e : I × I // e.1 ≠ e.2}) : Y.Opens :=
    ⟨{y | s y = e}, s.isLocallyConstant.isOpen_fiber e⟩
  have hcov : ⨆ i, (U i).ι.opensRange = ⊤ := by
    simp only [Scheme.Opens.opensRange_ι]
    exact top_unique fun y _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨s y,rfl⟩
  have hd (i j) (h : i ≠ j) : Disjoint (U i).ι.opensRange (U j).ι.opensRange := by
    rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι, ← TopologicalSpace.Opens.coe_disjoint]
    exact Set.disjoint_left.mpr fun y (hi : s y = i) (hj : s y = j) ↦ h (hi.symm.trans hj)
  obtain ⟨c⟩ := nonempty_isColimit_cofanMk_of (fun i ↦ (U i).ι) hcov (fun i j h ↦ hd i j h)
  let f := Cofan.IsColimit.desc c (fun i ↦ (U i).ι ≫ p ≫ vertex ℚ i.property)
  have hf (i) : (U i).ι ≫ f = (U i).ι ≫ p ≫ vertex ℚ i.property :=
    Cofan.IsColimit.fac c _ i
  have hp : f ≫ structureMap weight ℚ = p := by
    refine Cofan.IsColimit.hom_ext c _ _ fun i ↦ ?_
    change (U i).ι ≫ f ≫ _ = (U i).ι ≫ p
    have hv : vertex ℚ i.property ≫ structureMap weight ℚ = 𝟙 _ := by
      apply ext_to_Spec
      apply CommRingCat.hom_ext
      exact Subsingleton.elim _ _
    rw [← Category.assoc, hf, Category.assoc, Category.assoc, hv, Category.comp_id]
  have ht (χ : Multiplicative (DiagonalToric.Lattice I) →* ℚˣ) :
      f ≫ MonomialAction.act (degree weight) (χ.comp (exponent I).toMultiplicative) = f := by
    refine Cofan.IsColimit.hom_ext c _ _ fun i ↦ ?_
    change (U i).ι ≫ f ≫ _ = (U i).ι ≫ f
    rw [← Category.assoc, hf, Category.assoc, Category.assoc, vertex_act]
  refine ⟨⟨f, hp, fun t ↦ ht (flipCharacter t)⟩, ?_, ?_, ht⟩
  · intro y
    let z : U (s y) := ⟨y, rfl⟩
    change supported ℚ (((U (s y)).ι ≫ f) z) _ _
    rw [hf]
    exact supported_vertex ℚ (s y).property _
  · rintro ⟨g, hg, hfix⟩ hs
    apply Subtype.ext
    refine Cofan.IsColimit.hom_ext c _ _ fun i ↦ ?_
    change (U i).ι ≫ g = (U i).ι ≫ f
    have ha (t : I) : ((U i).ι ≫ g) ≫ flipAction t = (U i).ι ≫ g := by
      rw [Category.assoc, hfix]
    have h (z : U i) : supported ℚ (((U i).ι ≫ g) z) i.val.1 i.val.2 := by
      have hz := hs ((U i).ι z)
      rw [show s ((U i).ι z) = i from z.property] at hz
      exact hz
    rw [hf, (fixed_on_chart_iff_vertex i.property _ h).mp ⟨ha _, ha _⟩,
      Category.assoc (U i).ι g, hg, Category.assoc]

/-- The inverse construction glues vertices on the clopen fibers of the labels. -/
theorem exists_unique_fixed_family (s : LocallyConstant Y {e : I × I // e.1 ≠ e.2}) :
    ∃! f : FixedFamily I p,
      ∀ y, supported ℚ (f.val y) (s y).val.1 (s y).val.2 := by
  obtain ⟨f, h, hu, _⟩ := glue_vertices p s
  exact ⟨f, h, hu⟩

variable [Nontrivial I]

theorem exists_unique_vertex_labels (f : FixedFamily I p) :
    ∃! s : LocallyConstant Y {e : I × I // e.1 ≠ e.2},
      ∀ y, supported ℚ (f.val y) (s y).val.1 (s y).val.2 := by
  choose a b h using fun y ↦ exists_supported ℚ (f.val y)
  have hab (y) : a y ≠ b y := by
    obtain ⟨t, ht⟩ := exists_ne (a y)
    intro e
    have hh := h y
    rw [← e] at hh
    exact not_mem_chart_of_translation_fixed ℚ (a y) (flipCharacter (a y))
      (flipCharacter_ne_one ht.symm) f.val (f.property.2 _) y hh
  let s (y : Y) : {e : I × I // e.1 ≠ e.2} := ⟨(a y, b y), hab y⟩
  have hs : IsLocallyConstant s := by
    apply IsLocallyConstant.iff_isOpen_fiber.mpr
    rintro ⟨⟨i,j⟩, hij⟩
    have he : s ⁻¹' {⟨(i,j), hij⟩} = {y | supported ℚ (f.val y) i j} := by
      ext y
      change s y = ⟨(i,j), hij⟩ ↔ supported ℚ (f.val y) i j
      rw [Subtype.ext_iff]
      change (a y, b y) = (i,j) ↔ _
      rw [Prod.mk.injEq]
      exact ⟨fun ⟨hi,hj⟩ ↦ by rw [← hi,← hj]; exact h y,
        supported_unique_of_all_flips f.val f.property.2 y (h y)⟩
    rw [he]
    exact (Proj.basicOpen (grades ℚ I) (entry ℚ i j)).isOpen.preimage f.val.continuous
  refine ⟨⟨s, hs⟩, h, fun r hr ↦ LocallyConstant.ext fun y ↦ ?_⟩
  obtain ⟨hi,hj⟩ := supported_unique_of_all_flips f.val f.property.2 y (hr y) (h y)
  exact Subtype.ext (Prod.ext hi hj)

/-- The simultaneous fixed families are precisely locally constant choices
of an ordered pair of distinct labels, also on nonreduced test schemes. -/
def fixedFamilyEquiv :
    FixedFamily I p ≃ LocallyConstant Y {e : I × I // e.1 ≠ e.2} where
  toFun f := (exists_unique_vertex_labels p f).exists.choose
  invFun s := (exists_unique_fixed_family p s).exists.choose
  left_inv f := by
    let s := (exists_unique_vertex_labels p f).exists.choose
    exact (exists_unique_fixed_family p s).unique
      (exists_unique_fixed_family p s).exists.choose_spec
      (exists_unique_vertex_labels p f).exists.choose_spec
  right_inv s := by
    let f := (exists_unique_fixed_family p s).exists.choose
    exact (exists_unique_vertex_labels p f).unique
      (exists_unique_vertex_labels p f).exists.choose_spec
      (exists_unique_fixed_family p s).exists.choose_spec

theorem fixedFamilyEquiv_supported (f : FixedFamily I p) (y : Y) :
    supported ℚ (f.val y) (fixedFamilyEquiv p f y).val.1 (fixedFamilyEquiv p f y).val.2 :=
  (exists_unique_vertex_labels p f).exists.choose_spec y

/-- Fixedness under the finitely many label flips detects fixedness
under every rational torus translation. -/
theorem fixed_iff_all_characters (f : Y ⟶ variety ℚ I) :
    (∀ t, f ≫ flipAction t = f) ↔
      ∀ χ : Multiplicative (DiagonalToric.Lattice I) →* ℚˣ,
        f ≫ MonomialAction.act (degree weight) (χ.comp (exponent I).toMultiplicative) = f := by
  refine ⟨fun h ↦ ?_, fun h t ↦ h (flipCharacter t)⟩
  let b := f ≫ structureMap weight ℚ
  let g : FixedFamily I b := ⟨f, rfl, h⟩
  obtain ⟨s, hs, _⟩ := exists_unique_vertex_labels b g
  obtain ⟨f', _, hu, ht⟩ := glue_vertices b s
  rw [← hu g hs] at ht
  exact ht

/-- Pulling back a fixed family pulls back its labels pointwise. -/
theorem fixedFamilyEquiv_comp {Z : Scheme.{0}} (g : Z ⟶ Y) (f : FixedFamily I p) (z : Z) :
    fixedFamilyEquiv (g ≫ p) (I := I)
      ⟨g ≫ f.val, by rw [Category.assoc, f.property.1],
        fun t ↦ by rw [Category.assoc, f.property.2]⟩ z = fixedFamilyEquiv p f (g z) := by
  let h : FixedFamily I (g ≫ p) :=
    ⟨g ≫ f.val, by rw [Category.assoc, f.property.1],
      fun t ↦ by rw [Category.assoc, f.property.2]⟩
  have he := supported_unique_of_all_flips h.val h.property.2 z
    (fixedFamilyEquiv_supported _ h z) (fixedFamilyEquiv_supported _ f (g z))
  exact Subtype.ext (Prod.ext he.1 he.2)

end HodgeConjecture.ToricResidualExclusion
