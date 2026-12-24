module

public import HodgeConjecture.Geometry.MonomialAction
public import HodgeConjecture.Geometry.MonomialPushout
public import HodgeConjecture.Geometry.LocalPullback

/-!
# Base change for projective monoid schemes generated in degree one

The inverse image of each monomial chart is a monomial chart. Normalizing
the chart variable to one realizes its coordinate algebra as a quotient
compatible with any coefficient change. Thus the projective scheme over
the new coefficients represents the scheme-theoretic fiber product.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.MonomialAction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AddMonoidAlgebra HomogeneousLocalization Graded
open MonomialChart (normalize coordinate_mem chart)

universe u

section General

variable {A B σ τ : Type u} [CommRing A] [CommRing B] [SetLike σ A] [SetLike τ B]
    [AddSubgroupClass σ A] [AddSubgroupClass τ B] {𝒜 : ℕ → σ} {ℬ : ℕ → τ}
    [GradedRing 𝒜] [GradedRing ℬ] (g : 𝒜 →+*ᵍ ℬ)
    (hg : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map g)
    {x : A} {y : B}

/-- Chart map with a specified representative for the image of the denominator. -/
def onChart (h : g x = y) : Away 𝒜 x →+* Away ℬ y := by
  subst y
  exact Away.map g x

variable (h : g x = y)

theorem onChart_mk (hx : x ∈ 𝒜 1) (hy : y ∈ ℬ 1)
    (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • 1)) :
    onChart g h (Away.mk 𝒜 hx n a ha) = Away.mk ℬ hy n (g a) (map_mem g ha) := by
  subst y
  exact Away.map_mk g x hx n a ha

include hg in
theorem onChart_square (hx : x ∈ 𝒜 1) (hy : y ∈ ℬ 1) :
    IsPullback (Spec.map (CommRingCat.ofHom (onChart g h)))
      (Proj.awayι ℬ y hy Nat.zero_lt_one) (Proj.awayι 𝒜 x hx Nat.zero_lt_one)
      (Proj.map g hg) := by
  subst y
  exact IsOpenImmersion.isPullback _ _ _ _
    (Proj.awayι_comp_map g hg Nat.zero_lt_one x hx)
    (by rw [Proj.opensRange_awayι, Proj.opensRange_awayι, Proj.map_preimage_basicOpen])

end General

variable {M : Type u} [AddCommMonoid M] (d : M →+ ℕ)
    {R S : Type u} [CommRing R] [CommRing S] (s : M) (hs : d s = 1)

/-- The scheme structure morphism to the coefficient ring. -/
def toBase (R : Type u) [CommRing R] : Proj (grades d R) ⟶ Spec (.of R) :=
  Proj.toSpecZero (grades d R) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R ↥(grades d R 0)))

abbrev inclusion (R : Type u) [CommRing R] (s : M) (hs : d s = 1) :=
  Proj.awayι (grades d R) (single s 1) (coordinate_mem d R s hs) Nat.zero_lt_one

theorem gradedMap_base (f : R →+* S) (x : AddMonoidAlgebra R M) :
    gradedMap d f 1 x = mapRingHom M f x := by
  rw [← sum_coeff_single x, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [gradedMap_single, MonoidHom.one_apply, Units.val_one, mul_one, mapRingHom_single]

theorem gradedMap_base_coord (f : R →+* S) : gradedMap d f 1 (single s 1) = single s 1 := by
  rw [gradedMap_base, mapRingHom_single, map_one]

def chartChange (f : R →+* S) : chart d R s →+* chart d S s :=
  onChart (gradedMap d f 1) (gradedMap_base_coord d s f)

theorem chartChange_normalize (f : R →+* S) (x : AddMonoidAlgebra R M) :
    chartChange d s f (normalize d R s hs x) = normalize d S s hs (mapRingHom M f x) := by
  rw [← sum_coeff_single x, Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MonomialChart.normalize_single, chartChange,
    onChart_mk _ _ _ (coordinate_mem d S s hs), ← gradedMap_base d]
  exact (MonomialChart.dehomogenize_of_mem (grades d S) (coordinate_mem d S s hs)
    (map_mem (gradedMap d f 1) (single_mem_gradeBy d m _))).symm

theorem chart_square (f : R →+* S) :
    IsPullback (Spec.map (CommRingCat.ofHom (chartChange d s f)))
      (inclusion d S s hs) (inclusion d R s hs) (projMap d f 1) :=
  onChart_square (gradedMap d f 1) (irrelevant_le d f 1) (gradedMap_base_coord d s f)
    (coordinate_mem d R s hs) (coordinate_mem d S s hs)

variable {J : Type u} (w : J → M)

/-- The monomial charts with a specified covering certificate. -/
def cover (h : ∀ j, d (w j) = 1) (hc : ∀ x : Proj (grades d R), ∃ j,
    x ∈ Proj.basicOpen (grades d R) (single (w j) 1)) :
    (Proj (grades d R)).AffineOpenCover where
  I₀ := J
  X j := .of (chart d R (w j))
  f j := inclusion d R (w j) (h j)
  idx x := (hc x).choose
  covers x := by
    change x ∈ (Proj.awayι (grades d R) _ (coordinate_mem d R (w (hc x).choose)
      (h (hc x).choose)) Nat.zero_lt_one).opensRange
    rw [Proj.opensRange_awayι]
    exact (hc x).choose_spec

theorem inclusion_toBase (R : Type u) [CommRing R] :
    inclusion d R s hs ≫ toBase d R =
      Spec.map (CommRingCat.ofHom (MonomialChart.scalar d R s hs)) := by
  rw [inclusion, toBase, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  congr 1
  ext r
  change Localization.mk (single (0 : M) r) (1 : Submonoid.powers (single s (1 : R))) =
    (MonomialChart.scalar d R s hs r).val
  rw [MonomialChart.scalar_apply, MonomialChart.normalize_single, Away.val_mk]
  exact congrArg (Localization.mk (single (0 : M) r))
    (Subtype.ext (by simp))

/-- Base change on a chart is the spectrum of the coefficient pushout. -/
theorem chart_baseChange (f : R →+* S) :
    IsPullback (Spec.map (CommRingCat.ofHom (chartChange d s f)))
      (inclusion d S s hs ≫ toBase d S) (inclusion d R s hs ≫ toBase d R)
      (Spec.map (CommRingCat.ofHom f)) := by
  rw [inclusion_toBase, inclusion_toBase]
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (MonomialChart.chartPushout d s hs f _ (chartChange_normalize d s hs f))

/-- The Proj family is the actual scheme fiber product. -/
theorem isPullback (h : ∀ j, d (w j) = 1)
    (hc : ∀ x : Proj (grades d R), ∃ j,
      x ∈ Proj.basicOpen (grades d R) (single (w j) 1)) (f : R →+* S) :
    IsPullback (projMap d f 1) (toBase d S) (toBase d R) (Spec.map (CommRingCat.ofHom f)) := by
  exact LocalPullback.of_cover _ _ _ _ (cover d w h hc).openCover
    (fun j ↦ Spec (.of (chart d S (w j))))
    (fun j ↦ inclusion d S (w j) (h j))
    (fun j ↦ Spec.map (CommRingCat.ofHom (chartChange d (w j) f)))
    (fun j ↦ chart_square d (w j) (h j) f)
    (fun j ↦ chart_baseChange d (w j) (h j) f)

end HodgeConjecture.MonomialAction

end
