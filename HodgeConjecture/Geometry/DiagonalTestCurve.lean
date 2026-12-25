module

public import HodgeConjecture.Geometry.DiagonalComplexPoints
public import HodgeConjecture.Geometry.DiagonalSaturation
public import HodgeConjecture.Geometry.MonomialChartScaling
public import HodgeConjecture.Geometry.ProjectiveLine

/-!
# A compactified one-parameter subgroup in the diagonal model

Choose a label i and a different label j. On the finite chart the
coordinate (a,b) is t^(1 + [b=i] - [a=i]). The (i,j) coordinate is
one, the diagonal is t, and (j,i) is t². On the other chart use the
transpose of this parametrization. The common Laurent rescaling is t².
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace HodgeConjecture.DiagonalTestCurve

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AddMonoidAlgebra
open ProjectiveToric DiagonalWeights DiagonalToric MonomialChart
open scoped Polynomial

variable {I : Type} [DecidableEq I] {i j : I}

local notation "M" => semigroup (weight (I := I))

def powers (i : I) : Multiplicative M →* Polynomial ℂ where
  toFun m := Polynomial.X ^ slackMap I m.toAdd {i}
  map_one' := by
    change Polynomial.X ^ slackMap I 0 {i} = (1 : Polynomial ℂ)
    rw [map_zero, Pi.zero_apply, pow_zero]
  map_mul' m n := by
    change Polynomial.X ^ slackMap I (m.toAdd + n.toAdd) {i} = (_ : Polynomial ℂ)
    rw [map_add, Pi.add_apply, pow_add]

def evaluate (i : I) : DiagonalToric.Ring ℂ I →+* Polynomial ℂ :=
  (AddMonoidAlgebra.lift ℂ (Polynomial ℂ) M (powers i)).toRingHom

theorem evaluate_single (i : I) (m : M) (r : ℂ) :
    evaluate i (single m r) = Polynomial.C r * Polynomial.X ^ slackMap I m {i} := by
  change AddMonoidAlgebra.lift ℂ (Polynomial ℂ) M (powers i) (single m r) = _
  rw [lift_single, Polynomial.C_mul']
  rfl

theorem evaluate_forward (hij : i ≠ j) : evaluate i (entry ℂ i j) = 1 := by
  rw [entry, coordinate, evaluate_single]
  simp [slackMap, generator, weight, hij.symm]

theorem evaluate_reverse (hij : i ≠ j) : evaluate i (entry ℂ j i) = Polynomial.X ^ 2 := by
  rw [entry, coordinate, evaluate_single]
  simp [slackMap, generator, weight, hij.symm]

theorem evaluate_diagonal (i a : I) : evaluate i (entry ℂ a a) = Polynomial.X := by
  rw [entry, coordinate, evaluate_single]
  simp [slackMap, generator, weight]

variable (hij : i ≠ j)

def chartMap : Spec (.of (Polynomial ℂ)) ⟶ variety ℂ I :=
  specToProj (DiagonalToric.grades ℂ I) (entry ℂ i j) (entry_mem ℂ i j)
    (evaluate i) (evaluate_forward hij)

theorem chartMap_over :
    chartMap hij ≫ structureMap weight ℂ = projectiveLineAffineStructureMorphism ℂ := by
  let s := generator weight (i,j)
  change (Spec.map (CommRingCat.ofHom (evaluateAway _ _ _ (evaluate_forward hij))) ≫
    MonomialAction.inclusion (degree weight) ℂ s rfl) ≫
    MonomialAction.toBase (degree weight) ℂ = _
  rw [Category.assoc, MonomialAction.inclusion_toBase, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change evaluateAway _ _ _ (evaluate_forward hij)
    (MonomialChart.scalar (degree weight) ℂ s rfl c) = Polynomial.C c
  rw [MonomialChart.scalar_apply, normalize_single, evaluateAway_mk, evaluate_single]
  simp

open LaurentPolynomial

def laurent (i : I) : DiagonalToric.Ring ℂ I →+* LaurentPolynomial ℂ :=
  Polynomial.toLaurent.comp (evaluate i)

def reversed (i : I) : DiagonalToric.Ring ℂ I →+* LaurentPolynomial ℂ :=
  invert.toRingEquiv.toRingHom.comp ((laurent i).comp (gradedTranspose ℂ).toRingHom)

theorem laurent_single (i : I) (m : M) (c : ℂ) :
    laurent i (single m c) = LaurentPolynomial.C c * T (slackMap I m {i}) := by
  rw [laurent, RingHom.comp_apply, evaluate_single, Polynomial.toLaurent_C_mul_X_pow]

theorem reversed_single (i : I) (m : M) (c : ℂ) :
    reversed i (single m c) =
      LaurentPolynomial.C c * T (-(slackMap I (transposeMonoid m) {i} : ℤ)) := by
  change invert (laurent i (gradedTranspose ℂ (single m c))) = _
  rw [gradedTranspose_single, laurent_single, map_mul, invert_C, invert_T]

include hij in
theorem rescale (n : ℕ) (x : DiagonalToric.Ring ℂ I) (hx : x ∈ DiagonalToric.grades ℂ I n) :
    laurent i x = reversed i x * laurent i (gradedTranspose ℂ (entry ℂ i j)) ^ n := by
  have hg : laurent i (gradedTranspose ℂ (entry ℂ i j)) = T 2 := by
    rw [gradedTranspose_entry, laurent, RingHom.comp_apply, evaluate_reverse hij,
      Polynomial.toLaurent_X_pow]
    rfl
  rw [hg, ← sum_coeff_single x, Finsupp.sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hd : m.val.1 = n := hx m hm
  rw [laurent_single, reversed_single, T_pow, mul_assoc, ← T_add,
    slackMap_apply, slackMap_apply]
  simp only [Finset.sum_singleton, transposeMonoid, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, Pi.neg_apply]
  congr 2
  omega

open HomogeneousLocalization

/-- Base change of an affine chart evaluation. The same calculation
specializes a chart at a point and restricts it to the Laurent overlap. -/
theorem comp_chart {A : Type} [CommRing A] (φ : DiagonalToric.Ring ℂ I →+* Polynomial ℂ)
    (hf : φ (entry ℂ i j) = 1) (g : Polynomial ℂ →+* A)
    (ψ : DiagonalToric.Ring ℂ I →+* A) (hg : ψ (entry ℂ i j) = 1)
    (he : ∀ x, g (φ x) = ψ x) :
    Spec.map (CommRingCat.ofHom g) ≫
        specToProj (DiagonalToric.grades ℂ I) (entry ℂ i j) (entry_mem ℂ i j) φ hf =
      specToProj (DiagonalToric.grades ℂ I) (entry ℂ i j) (entry_mem ℂ i j) ψ hg := by
  unfold specToProj
  rw [← Category.assoc, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  obtain ⟨n,x,hx,rfl⟩ := Away.mk_surjective _ (entry_mem ℂ i j) a
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    evaluateAway_mk]
  exact he x

/-- Homogeneous rescaling makes opposite chart maps agree on the overlap. -/
theorem overlap_of_rescale (f : Spec (.of (Polynomial ℂ)) ⟶ variety ℂ I)
    (l r : DiagonalToric.Ring ℂ I →+* LaurentPolynomial ℂ) (hf : l (entry ℂ i j) = 1)
    (hl : projectiveLinePuncturedChart ℂ ≫ f =
      specToProj (DiagonalToric.grades ℂ I) (entry ℂ i j) (entry_mem ℂ i j) l hf)
    (he : ∀ x, r (gradedTranspose ℂ x) = invert (l x))
    (hs : ∀ n x, x ∈ DiagonalToric.grades ℂ I n →
      l x = r x * l (gradedTranspose ℂ (entry ℂ i j)) ^ n) :
    projectiveLinePuncturedChart ℂ ≫ f =
      (projectiveLineInversionIso ℂ).hom ≫ projectiveLinePuncturedChart ℂ ≫
        f ≫ transpose ℂ := by
  have hg : r (gradedTranspose ℂ (entry ℂ i j)) = 1 := by rw [he, hf, map_one]
  have hc := specToProj_comp_map (DiagonalToric.grades ℂ I) (entry ℂ i j) (entry_mem ℂ i j)
    l hf (gradedTranspose ℂ) (transpose_irrelevant_le ℂ) r hg
    invert.toRingEquiv.toRingHom he
  have hscale := specToProj_rescale (DiagonalToric.grades ℂ I) (entry ℂ i j)
    (gradedTranspose ℂ (entry ℂ i j)) (entry_mem ℂ i j)
    ((gradedTranspose ℂ).map_mem (entry_mem ℂ i j)) l r hf hg hs
  rw [← hscale, ← hl] at hc
  change (projectiveLinePuncturedChart ℂ ≫ f) ≫ transpose ℂ =
    (projectiveLineInversionIso ℂ).hom ≫ projectiveLinePuncturedChart ℂ ≫ f at hc
  rw [← cancel_mono (transposeIso (I := I) ℂ).hom]
  change _ ≫ transpose ℂ = _ ≫ transpose ℂ
  rw [hc, Category.assoc, Category.assoc, Category.assoc, transpose_twice, Category.comp_id]

/-- Glue any such chart and its transpose by projective inversion. -/
def glueOpposites (f : Spec (.of (Polynomial ℂ)) ⟶ variety ℂ I)
    (ho : projectiveLinePuncturedChart ℂ ≫ f =
      (projectiveLineInversionIso ℂ).hom ≫ projectiveLinePuncturedChart ℂ ≫
        f ≫ transpose ℂ) :
    {g : projectiveLine ℂ ⟶ variety ℂ I //
      ∀ t : (projectiveLineGluingData ℂ).J, (projectiveLineGluingData ℂ).ι t ≫ g =
        if t.down then f ≫ transpose ℂ else f} := by
  let atChart (t : (projectiveLineGluingData ℂ).J) :=
    if t.down then f ≫ transpose ℂ else f
  let D := projectiveLineGluingData ℂ
  have rev : projectiveLinePuncturedChart ℂ ≫ f ≫ transpose ℂ =
      (projectiveLineInversionIso ℂ).inv ≫ projectiveLinePuncturedChart ℂ ≫ f := by
    rw [ho, Iso.inv_hom_id_assoc]
  refine ⟨Multicoequalizer.desc D.toGlueData.diagram _ (atChart) ?_,
    fun t ↦ Multicoequalizer.π_desc (I := D.toGlueData.diagram) _ _ _ t⟩
  rintro ⟨⟨a⟩, ⟨b⟩⟩
  change D.f ⟨a⟩ ⟨b⟩ ≫ atChart ⟨a⟩ =
    D.t ⟨a⟩ ⟨b⟩ ≫ D.f ⟨b⟩ ⟨a⟩ ≫ atChart ⟨b⟩
  cases a <;> cases b
  · simp [D, projectiveLineGluingData, GlueData.ofGlueData', GlueData'.f', projectiveLineGluingData']
  · simpa [D, projectiveLineGluingData, GlueData.ofGlueData', GlueData'.f',
      projectiveLineGluingData', atChart, CategoryTheory.eqToHom_comp_iff] using ho
  · simpa [D, projectiveLineGluingData, GlueData.ofGlueData', GlueData'.f',
      projectiveLineGluingData', atChart, CategoryTheory.eqToHom_comp_iff] using rev
  · simp [D, projectiveLineGluingData, GlueData.ofGlueData', GlueData'.f', projectiveLineGluingData']

/-- The two parametrizations agree over the actual Laurent overlap. -/
theorem overlap :
    projectiveLinePuncturedChart ℂ ≫ chartMap hij =
      (projectiveLineInversionIso ℂ).hom ≫ projectiveLinePuncturedChart ℂ ≫
        chartMap hij ≫ transpose ℂ := by
  have hf : laurent i (entry ℂ i j) = 1 := by
    rw [laurent, RingHom.comp_apply, evaluate_forward hij, map_one]
  refine overlap_of_rescale (chartMap hij) (laurent i) (reversed i) hf
    (comp_chart (evaluate i) (evaluate_forward hij) Polynomial.toLaurent _ hf (fun _ ↦ rfl))
    ?_ (rescale hij)
  intro x
  change invert (laurent i (gradedTranspose ℂ (gradedTranspose ℂ x))) = _
  rw [← GradedRingHom.comp_apply, gradedTranspose_twice, GradedRingHom.id_apply]

def onChart (t : (projectiveLineGluingData ℂ).J) :
    Spec (.of (Polynomial ℂ)) ⟶ variety ℂ I :=
  if t.down then chartMap hij ≫ transpose ℂ else chartMap hij

def withCharts :
    {f : projectiveLine ℂ ⟶ variety ℂ I //
      ∀ t : (projectiveLineGluingData ℂ).J,
        (projectiveLineGluingData ℂ).ι t ≫ f = onChart hij t} :=
  glueOpposites (chartMap hij) (overlap hij)

/-- Compactify the one-parameter subgroup by the opposite affine chart. -/
def curve : projectiveLine ℂ ⟶ variety ℂ I := (withCharts hij).val

@[reassoc]
theorem x_curve : projectiveLineXChart ℂ ≫ curve hij = chartMap hij :=
  (withCharts hij).property (projectiveLineXIndex ℂ)

@[reassoc]
theorem y_curve : projectiveLineYChart ℂ ≫ curve hij = chartMap hij ≫ transpose ℂ :=
  (withCharts hij).property (projectiveLineYIndex ℂ)

theorem curve_over :
    curve hij ≫ structureMap weight ℂ = (projectiveLine ℂ ↘ Spec (.of ℂ)) := by
  apply (projectiveLineOpenCover ℂ).hom_ext
  rintro ⟨a⟩
  cases a
  · change projectiveLineXChart ℂ ≫ curve hij ≫ _ = projectiveLineXChart ℂ ≫ _
    rw [x_curve_assoc, chartMap_over, projectiveLineXChart_comp_structureMorphism]
  · change projectiveLineYChart ℂ ≫ curve hij ≫ _ = projectiveLineYChart ℂ ≫ _
    rw [y_curve_assoc, transpose_over, chartMap_over,
      projectiveLineYChart_comp_structureMorphism]

end HodgeConjecture.DiagonalTestCurve
