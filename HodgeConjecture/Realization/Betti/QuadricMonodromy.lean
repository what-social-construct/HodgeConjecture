module

public import HodgeConjecture.Geometry.QuadricRulings
public import HodgeConjecture.Geometry.QuadricVanishingSphere
public import HodgeConjecture.Realization.Betti.Examples.ProjectiveLineReciprocal
public import HodgeConjecture.Realization.Betti.Examples.ProjectiveLineSquareFiber
public import HodgeConjecture.Realization.Betti.ProjectiveLineProductSwap

/-!
# Monodromy in Segre coordinates

Changing the square root of the parameter exchanges the two factors and
applies the projective transformation [u : v] ↦ [v : −u] to each one.
This transformation has degree one. Thus the induced pullback on the
original singular H² of the product is the factor exchange.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.QuadricMonodromy

open CategoryTheory ProjectiveLineComplexPoints ProjectiveLineProductComplexPoints
open ProjectiveLineProductBetti ProjectiveLineProductGraph ProjectiveLineBettiCohomology
open ProjectiveLineProductFiberSupportedClass (firstMap secondMap)
open ProjectiveLineReciprocal ProjectiveLineSquareFiber
open SingularCochains

/-- On the finite chart the map is z ↦ −1/z, exchanging zero and infinity. -/
def J : Line ⟶ Line := reciprocalMap ≫ deckMap

@[simp] theorem J_zero : J (finite 0) = infinity := by
  change deckMap (reciprocalMap (finite 0)) = _
  rw [reciprocalMap_zero, deckMap_infinity]

@[simp] theorem J_infinity : J infinity = finite 0 := by
  change deckMap (reciprocalMap infinity) = _
  rw [reciprocalMap_infinity, deckMap_finite, neg_zero]

theorem J_finite {z : ℂ} (hz : z ≠ 0) : J (finite z) = finite (-z⁻¹) := by
  change deckMap (reciprocalMap (finite z)) = _
  rw [reciprocalMap_finite, reciprocal_eq_finite_inv z hz, deckMap_finite]

theorem J_involutive : Function.Involutive J := by
  intro p
  rcases finite_or_infinity p with ⟨z, rfl⟩ | rfl
  · by_cases hz : z = 0
    · rw [hz, J_zero, J_infinity]
    · rw [J_finite hz, J_finite (neg_ne_zero.mpr (inv_ne_zero hz)), inv_neg, inv_inv, neg_neg]
  · rw [J_infinity, J_zero]

theorem cohomologyPullback_J : cohomologyPullback J 2 = 𝟙 _ := by
  rw [J, cohomologyPullback_comp, deck_cohomologyPullback,
    cohomologyPullback_reciprocal_two, Category.id_comp]

/-- The two chart coordinates on the product scheme's complex points. -/
def coordinates : ProductSpace ≃ₜ Point × Point :=
  pointsHomeomorph.trans (canonicalHomeomorph.symm.prodCongr canonicalHomeomorph.symm)

theorem coordinates_apply (x : ProductSpace) :
    coordinates x = (firstMap x, secondMap x) := rfl

/-- Transport between the two choices of square root on the product space. -/
def monodromyMap : ProductSpace ⟶ ProductSpace :=
  TopCat.ofHom ⟨fun x ↦ coordinates.symm (J (secondMap x), J (firstMap x)),
    coordinates.symm.continuous.comp
      ((J.hom.continuous.comp secondMap.hom.continuous).prodMk
        (J.hom.continuous.comp firstMap.hom.continuous))⟩

theorem coordinates_monodromy (x : ProductSpace) :
    coordinates (monodromyMap x) = (J (secondMap x), J (firstMap x)) :=
  coordinates.apply_symm_apply _

@[simp] theorem first_monodromy (x : ProductSpace) :
    firstMap (monodromyMap x) = J (secondMap x) :=
  congrArg Prod.fst (coordinates_monodromy x)

@[simp] theorem second_monodromy (x : ProductSpace) :
    secondMap (monodromyMap x) = J (firstMap x) :=
  congrArg Prod.snd (coordinates_monodromy x)

theorem monodromyMap_involutive : Function.Involutive monodromyMap := by
  intro x
  apply coordinates.injective
  rw [coordinates_monodromy, second_monodromy, first_monodromy, J_involutive, J_involutive,
    coordinates_apply]

theorem monodromyMap_first : monodromyMap ≫ firstMap = secondMap ≫ J := by
  ext x : 1
  exact first_monodromy x

theorem monodromyMap_second : monodromyMap ≫ secondMap = firstMap ≫ J := by
  ext x : 1
  exact second_monodromy x

/-- Native rational singular pullback of the parameter change. -/
def monodromy : ProductH2 →ₗ[ℚ] ProductH2 := (cohomologyPullback monodromyMap 2).hom

private theorem firstClass_eq :
    firstClass = cohomologyPullback firstMap 2 coverGenerator := by
  rw [firstMap, cohomologyPullback_comp]
  rfl

private theorem secondClass_eq :
    secondClass = cohomologyPullback secondMap 2 coverGenerator := by
  rw [secondMap, cohomologyPullback_comp]
  rfl

@[simp] theorem monodromy_first : monodromy firstClass = secondClass := by
  rw [firstClass_eq, secondClass_eq]
  change (cohomologyPullback firstMap 2 ≫ cohomologyPullback monodromyMap 2)
    coverGenerator = _
  rw [← cohomologyPullback_comp, monodromyMap_first, cohomologyPullback_comp,
    cohomologyPullback_J, Category.id_comp]

@[simp] theorem monodromy_second : monodromy secondClass = firstClass := by
  rw [firstClass_eq, secondClass_eq]
  change (cohomologyPullback secondMap 2 ≫ cohomologyPullback monodromyMap 2)
    coverGenerator = _
  rw [← cohomologyPullback_comp, monodromyMap_second, cohomologyPullback_comp,
    cohomologyPullback_J, Category.id_comp]

theorem monodromy_eq_swap : monodromy = swap := by
  apply LinearMap.ext
  intro z
  obtain ⟨a, b, rfl⟩ := ProjectiveLineProductSpanning.classes_span z
  simp only [map_add, map_smul, monodromy_first, monodromy_second, swap_first, swap_second]

open QuadricVanishingSphere QuadricRulings

/-- The homogeneous lift of J, up to a nonzero scalar in the chosen chart. -/
theorem representative_J (p : Point) :
    ∃ c : ℂ, c ≠ 0 ∧ ![representative p 1, -representative p 0] = c • representative (J p) := by
  rcases finite_or_infinity p with ⟨z, rfl⟩ | rfl
  · by_cases hz : z = 0
    · rw [hz, J_zero]
      exact ⟨-1, neg_ne_zero.mpr one_ne_zero, by simp⟩
    · rw [J_finite hz]
      exact ⟨z, hz, by simp [hz]⟩
  · rw [J_infinity]
    exact ⟨1, one_ne_zero, by simp⟩

/-- The matrix of the same projective point at the other square root
corresponds to the exchanged pair of transformed Segre factors. -/
theorem matrix_exchange {s c : ℂ} {v : Space} {p q : Point} (hc : c ≠ 0)
    (h : matrix s v = c • segre p q) :
    ∃ d : ℂ, d ≠ 0 ∧ matrix (-s) v = d • segre (J q) (J p) := by
  obtain ⟨a, ha, hpa⟩ := representative_J p
  obtain ⟨b, hb, hqb⟩ := representative_J q
  rw [segre, ← Matrix.smul_vecMulVec] at h
  have he : ![-(c • representative p) 1, (c • representative p) 0] =
      (-c * a) • representative (J p) := by
    rw [← smul_smul, ← hpa]
    simp
  refine ⟨b * (-c * a), mul_ne_zero hb (mul_ne_zero (neg_ne_zero.mpr hc) ha), ?_⟩
  rw [segre_exchange s v h, hqb, he, Matrix.smul_vecMulVec,
    Matrix.vecMulVec_smul, smul_smul, segre]

theorem matrix_exchange_unique {s c d : ℂ} {v : Space} {p q r t : Point} (hc : c ≠ 0)
    (h : matrix s v = c • segre p q) (h' : matrix (-s) v = d • segre r t) :
    J q = r ∧ J p = t := by
  obtain ⟨e, he, hm⟩ := matrix_exchange hc h
  exact smul_segre_unique he (hm.symm.trans h')

/-- Membership of a homogeneous vector in the projective point indexed by x. -/
def Represents (s : ℂ) (v : Space) (x : ProductSpace) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ matrix s v = c • segre (firstMap x) (secondMap x)

theorem Represents.nonzero_quadric {s : ℂ} {v : Space} {x : ProductSpace}
    (hx : Represents s v x) (hs : s ≠ 0) : v ∈ quadric (s ^ 2) ∧ v ≠ 0 := by
  obtain ⟨c, hc, he⟩ := hx
  rw [segre, ← Matrix.smul_vecMulVec] at he
  exact (mem_quadric_iff_segre hs v).mpr
    ⟨_, _, smul_ne_zero hc (representative_ne_zero _), representative_ne_zero _, he⟩

/-- Every product point comes from a nonzero homogeneous vector on the fiber. -/
theorem exists_vector {s : ℂ} (hs : s ≠ 0) (x : ProductSpace) :
    ∃ v : Space, v ∈ quadric (s ^ 2) ∧ v ≠ 0 ∧ Represents s v x := by
  obtain ⟨v, hv⟩ := (matrixEquiv s hs).surjective (segre (firstMap x) (secondMap x))
  have hx : Represents s v x := ⟨1, one_ne_zero, by rw [one_smul]; exact hv⟩
  exact ⟨v, (hx.nonzero_quadric hs).1, (hx.nonzero_quadric hs).2, hx⟩

/-- On a smooth fiber each nonzero vector gives a unique pair of projective coordinates. -/
theorem existsUnique_represents {s : ℂ} (hs : s ≠ 0) {v : Space}
    (hv : v ∈ quadric (s ^ 2)) (hne : v ≠ 0) : ∃! x : ProductSpace, Represents s v x := by
  obtain ⟨a, b, ha, hb, h⟩ := (mem_quadric_iff_segre hs v).mp ⟨hv, hne⟩
  obtain ⟨p, q, c, hc, he⟩ := exists_smul_segre (Matrix.vecMulVec_ne_zero ha hb)
  refine ⟨coordinates.symm (p, q), ?_, ?_⟩
  · refine ⟨c, hc, ?_⟩
    have hpq := coordinates.apply_symm_apply (p, q)
    rw [coordinates_apply, Prod.mk.injEq] at hpq
    rw [hpq.1, hpq.2, h, he]
  · rintro y ⟨d, hd, hy⟩
    apply coordinates.injective
    rw [coordinates_apply, Homeomorph.apply_symm_apply, Prod.mk.injEq]
    exact smul_segre_unique hd (hy.symm.trans (h.trans he))

/-- The parameter change is characterized on the actual product by the
two matrix presentations of one homogeneous point. -/
theorem represents_neg_iff {s : ℂ} {v : Space} {x : ProductSpace}
    (hx : Represents s v x) (y : ProductSpace) :
    Represents (-s) v y ↔ y = monodromyMap x := by
  obtain ⟨c, hc, he⟩ := hx
  constructor
  · rintro ⟨d, _, hd⟩
    apply coordinates.injective
    rw [coordinates_apply, coordinates_monodromy, eq_comm, Prod.mk.injEq]
    exact matrix_exchange_unique hc he hd
  · rintro rfl
    rw [Represents, first_monodromy, second_monodromy]
    exact matrix_exchange hc he

/-- Along any continuous lift of one turn this is precisely the endpoint change. -/
theorem endpoint_iff {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hsq : ∀ u ∈ Set.Icc (0 : ℝ) 1, f u ^ 2 = loop u)
    {v : Space} {x : ProductSpace} (hx : Represents (f 0) v x) (y : ProductSpace) :
    Represents (f 1) v y ↔ y = monodromyMap x := by
  rw [lift_endpoint hf hsq, represents_neg_iff hx]

end HodgeConjecture.QuadricMonodromy

end
