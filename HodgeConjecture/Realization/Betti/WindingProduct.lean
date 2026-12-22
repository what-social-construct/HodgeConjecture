module

public import Mathlib.Topology.ContinuousMap.Algebra
public import HodgeConjecture.Realization.Betti.PuncturedNeighborhood
public import HodgeConjecture.Realization.Betti.ProductSecondFactorH1Local
public import HodgeConjecture.Realization.Betti.SingularMayerVietorisNaturality

@[expose] public section

/-!
# Products and integer powers of winding classes

On the torus the two coordinate circles detect degree-one classes. Pull
back the circle cover along the second projection. A class vanishing on
each horizontal circle comes from the overlap's degree-zero group, which
is fixed by replacing the first coordinate by one. This proves detection
and hence the product formula on every source.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.SingularSupports

open CategoryTheory SingularCochains SingularSubcomplexes
open SingularMayerVietoris SingularMayerVietorisNaturality
open ProductSecondFactorCover ProductSecondFactorH1Local CircleTopology

private abbrev torus := TopCat.of (Circle × Circle)

private def horizontal (y : Circle) : TopCat.of Circle ⟶ torus :=
  TopCat.ofHom ⟨fun x ↦ (x, y), by fun_prop⟩

private def vertical : TopCat.of Circle ⟶ torus :=
  TopCat.ofHom ⟨fun y ↦ (1, y), by fun_prop⟩

private theorem horizontal_zero (z : Cohomology torus 1)
    (hz : cohomologyPullback (horizontal 1) 1 z = 0) (y : Circle) :
    cohomologyPullback (horizontal y) 1 z = 0 := by
  let γ := (PathConnectedSpace.joined y (1 : Circle)).somePath
  let H : (horizontal y).hom.Homotopy (horizontal 1).hom := {
    toFun := fun p ↦ (p.2, γ p.1)
    continuous_toFun := continuous_snd.prodMk (γ.continuous.comp continuous_fst)
    map_zero_left := fun x ↦ Prod.ext rfl γ.source
    map_one_left := fun x ↦ Prod.ext rfl γ.target }
  exact (congrArg (fun f ↦ f z)
    (SingularHomotopy.cohomologyPullback_eq_of_homotopic ⟨H⟩ 1)).trans hz

private theorem chart_zero (z : Cohomology torus 1)
    (hz : cohomologyPullback (horizontal 1) 1 z = 0)
    (W : Set Circle) [ContractibleSpace W] :
    cohomologyPullback (subsetInclusion torus (chart W)) 1 z = 0 := by
  obtain ⟨y⟩ : Nonempty W := inferInstance
  let s : TopCat.of Circle ⟶ TopCat.of ↥(chart (X := Circle) W) :=
    TopCat.ofHom ⟨fun x ↦ ⟨(x, y.val), y.property⟩, by fun_prop⟩
  let e := chartH1Iso Circle Circle W
  have he : e.hom ≫ cohomologyPullback s 1 = 𝟙 _ := by
    rw [chartH1Iso_hom, ← cohomologyPullback_comp,
      show s ≫ chartProjection Circle Circle W = 𝟙 _ from rfl, cohomologyPullback_id]
  have hs : Function.Injective (cohomologyPullback s 1) := by
    have he' : cohomologyPullback s 1 = e.inv := by
      apply (cancel_epi e.hom).mp
      rw [he, e.hom_inv_id]
    rw [he']
    exact e.toLinearEquiv.symm.injective
  apply hs
  rw [map_zero, ← ModuleCat.comp_apply, ← cohomologyPullback_comp]
  exact horizontal_zero z hz y.val

private def reset : torus ⟶ torus :=
  TopCat.ofHom ⟨Prod.snd, continuous_snd⟩ ≫ vertical

private theorem fixed_overlap (U V : Set Circle)
    (z : Cohomology (TopCat.of ↥(chart (X := Circle) U ∩ chart V)) 0) :
    cohomologyPullback (intersectionMap reset (chart U) (chart V) (chart U) (chart V)
      (fun _ hx ↦ hx) (fun _ hx ↦ hx)) 0 z = z := by
  let f := intersectionMap reset (chart U) (chart V) (chart U) (chart V)
    (fun _ hx ↦ hx) (fun _ hx ↦ hx)
  apply (cohomologyZeroIso _).toLinearEquiv.injective
  change (cohomologyZeroIso _).hom (cohomologyPullback (TopCat.ofHom f.hom) 0 z) =
    (cohomologyZeroIso _).hom z
  rw [SingularDegreeZeroNaturality.cohomologyZeroIso_pullback]
  apply SingularDegreeZero.eval_injective
  funext x
  rw [SingularDegreeZero.eval_pullback]
  apply SingularDegreeZero.eval_eq_of_joined
  let s : C(Circle, ↥(chart (X := Circle) U ∩ chart V)) :=
    ⟨fun y ↦ ⟨(y, x.val.2), x.property⟩, by fun_prop⟩
  exact (PathConnectedSpace.joined 1 x.val.1).map s.continuous

private theorem detect (z : Cohomology torus 1)
    (hh : cohomologyPullback (horizontal 1) 1 z = 0)
    (hv : cohomologyPullback vertical 1 z = 0) : z = 0 := by
  let U := chart (X := Circle) firstOpen
  let V := chart (X := Circle) secondOpen
  have hU : IsOpen U := isOpen_chart _ firstOpen_isOpen
  have hV : IsOpen V := isOpen_chart _ secondOpen_isOpen
  have hc : U ∪ V = Set.univ := chart_cover _ _ opens_cover
  have h : z ∈ LinearMap.range (connecting torus U V hU hV hc 0).hom := by
    have he := (unionSequence_exact torus U V hU hV hc 0).moduleCat_range_eq_ker
    rw [unionSequence_f, unionSequence_g] at he
    rw [he, LinearMap.mem_ker]
    change restriction torus U V 1 z = (0, 0)
    rw [restriction_apply]
    exact Prod.ext (chart_zero z hh firstOpen) (chart_zero z hh secondOpen)
  obtain ⟨b, hb⟩ := h
  change connecting torus U V hU hV hc 0 b = z at hb
  have hn := congrArg (fun f ↦ f b) (connecting_naturality reset U V U V
    (fun _ hx ↦ hx) (fun _ hx ↦ hx) hU hV hc hU hV hc 0)
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, fixed_overlap firstOpen secondOpen b,
    hb, reset, cohomologyPullback_comp, ModuleCat.comp_apply, hv, map_zero] at hn
  exact hn.symm

private def mulMap : torus ⟶ TopCat.of Circle :=
  TopCat.ofHom ⟨fun p ↦ p.1 * p.2, by fun_prop⟩

private def fstMap : torus ⟶ TopCat.of Circle := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
private def sndMap : torus ⟶ TopCat.of Circle := TopCat.ofHom ⟨Prod.snd, continuous_snd⟩

private theorem constant_zero (z : Cohomology (TopCat.of Circle) 1) :
    cohomologyPullback (TopCat.ofHom (ContinuousMap.const Circle (1 : Circle))) 1 z = 0 := by
  let f := TopCat.ofHom (ContinuousMap.const Circle ())
  let g := TopCat.ofHom (ContinuousMap.const Unit (1 : Circle))
  change cohomologyPullback (f ≫ g) 1 z = 0
  rw [cohomologyPullback_comp, ModuleCat.comp_apply,
    SingularContractible.cohomology_eq_zero Unit 1 (by decide) (cohomologyPullback g 1 z), map_zero]

private theorem primitive (z : Cohomology (TopCat.of Circle) 1) :
    cohomologyPullback mulMap 1 z =
      cohomologyPullback fstMap 1 z + cohomologyPullback sndMap 1 z := by
  apply sub_eq_zero.mp
  apply detect
  · have h : horizontal 1 ≫ mulMap = 𝟙 _ := by
      ext x : 1
      exact mul_one x
    rw [map_sub, map_add, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
      ← ModuleCat.comp_apply, ← cohomologyPullback_comp, ← cohomologyPullback_comp,
      ← cohomologyPullback_comp, h, show horizontal 1 ≫ fstMap = 𝟙 _ from rfl,
      show horizontal 1 ≫ sndMap = TopCat.ofHom (ContinuousMap.const Circle (1 : Circle))
        from rfl, constant_zero, add_zero, sub_self]
  · have h : vertical ≫ mulMap = 𝟙 _ := by
      ext x : 1
      exact one_mul x
    rw [map_sub, map_add, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
      ← ModuleCat.comp_apply, ← cohomologyPullback_comp, ← cohomologyPullback_comp,
      ← cohomologyPullback_comp, h, show vertical ≫ sndMap = 𝟙 _ from rfl,
      show vertical ≫ fstMap = TopCat.ofHom (ContinuousMap.const Circle (1 : Circle))
        from rfl, constant_zero, zero_add, sub_self]

variable {T : TopCat.{0}}

private theorem circle_mul (f g : C(T, Circle)) (z : Cohomology (TopCat.of Circle) 1) :
    cohomologyPullback (TopCat.ofHom (f * g)) 1 z =
      cohomologyPullback (TopCat.ofHom f) 1 z + cohomologyPullback (TopCat.ofHom g) 1 z := by
  let k := TopCat.ofHom (f.prodMk g)
  change cohomologyPullback (k ≫ mulMap) 1 z =
    cohomologyPullback (k ≫ fstMap) 1 z + cohomologyPullback (k ≫ sndMap) 1 z
  simp only [cohomologyPullback_comp, ModuleCat.comp_apply, primitive, map_add]

open PuncturedComplexCircle

/-- The angular class of the pointwise product is the sum of the angular classes. -/
theorem windingClass_mul (f g h : T ⟶ TopCat.of Plane)
    (hh : ∀ x, (h x : ℂ) = (f x : ℂ) * (g x : ℂ)) :
    windingClass h = windingClass f + windingClass g := by
  have he : (h ≫ TopCat.ofHom radial).hom =
      radial.comp f.hom * radial.comp g.hom := by
    apply ContinuousMap.ext
    intro x
    apply Circle.ext
    change (radial (h x) : ℂ) = ((radial (f x) * radial (g x) : Circle) : ℂ)
    simp only [Circle.coe_mul, radial_coe, hh, norm_mul, mul_inv, Complex.real_smul,
      Complex.ofReal_mul]
    ring
  exact (congrArg (fun k ↦ cohomologyPullback (TopCat.ofHom k) 1
    CircleCohomology.coverGenerator) he).trans (circle_mul (T := T) _ _ _)

private def angularHom (T : TopCat.{0}) : C(T, Circle) →* Multiplicative (Cohomology T 1) :=
  MonoidHom.mk' (fun f ↦ Multiplicative.ofAdd
    (cohomologyPullback (TopCat.ofHom f) 1 CircleCohomology.coverGenerator))
    (fun f g ↦ congrArg Multiplicative.ofAdd (circle_mul (T := T) f g _))

/-- Powers with negative exponent encode poles with the opposite sign. -/
theorem windingClass_zpow (f g : T ⟶ TopCat.of Plane) (n : ℤ)
    (hg : ∀ x, (g x : ℂ) = (f x : ℂ) ^ n) :
    windingClass g = n • windingClass f := by
  have he : (g ≫ TopCat.ofHom radial).hom = radial.comp f.hom ^ n := by
    apply ContinuousMap.ext
    intro x
    apply Circle.ext
    change (radial (g x) : ℂ) = ((radial (f x) ^ n : Circle) : ℂ)
    simp only [Circle.coe_zpow, radial_coe, hg, norm_zpow, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_zpow, mul_zpow, inv_zpow]
  exact congrArg Multiplicative.toAdd
    ((congrArg (angularHom T) he).trans (map_zpow (angularHom T) _ n))

/-- On a punctured neighborhood a unit times a possibly negative power
contributes the unit winding and the signed multiple of the parameter winding. -/
theorem windingClass_mul_zpow (g u f : T ⟶ TopCat.of Plane) (m : ℤ)
    (h : ∀ x, (f x).val = (u x).val * (g x).val ^ m) :
    windingClass f = windingClass u + (m : ℚ) • windingClass g := by
  have hn (x : T) : (g x).val ≠ 0 := (g x).property
  let p : T ⟶ TopCat.of Plane := TopCat.ofHom
    ⟨fun x ↦ ⟨(g x).val ^ m, zpow_ne_zero _ (hn x)⟩,
      ((continuous_subtype_val.comp g.hom.continuous).zpow₀ m
        (fun x ↦ Or.inl (hn x))).subtype_mk _⟩
  rw [windingClass_mul u p f h, windingClass_zpow g p m (fun _ ↦ rfl),
    Int.cast_smul_eq_zsmul]

end HodgeConjecture.SingularSupports

end
