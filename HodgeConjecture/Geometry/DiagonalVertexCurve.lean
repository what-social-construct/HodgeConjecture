module

public import HodgeConjecture.Geometry.DiagonalTestCurve
public import HodgeConjecture.Geometry.DiagonalVertexTranspose
public import HodgeConjecture.Geometry.ProjectiveLineProductSections

/-!
# A projective line joining two opposite toric vertices

Use the exposing height of the ordered ray. The two extremal coordinates
are 1 and t⁴. The only surviving coordinate at the origin is (i,j).
Inversion glues this chart to its transpose at the other vertex.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace HodgeConjecture.DiagonalVertexCurve

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra
open ProjectiveToric DiagonalWeights DiagonalToric MonomialChart
open scoped Polynomial

variable {I : Type} [DecidableEq I] {i j : I}

local notation "M" => semigroup (weight (I := I))

def height (i j : I) : M →+ ℕ where
  toFun m := (vertexHeight i j m.val).toNat
  map_zero' := by change (vertexHeight i j 0).toNat = 0; simp
  map_add' m n := by
    change (vertexHeight i j (m.val + n.val)).toNat = _
    rw [map_add]
    exact Int.toNat_add (vertexHeight_face i j m).1 (vertexHeight_face i j n).1

theorem height_transpose (i j : I) (m : M) :
    height i j m + height i j (transposeMonoid m) = 4 * m.val.1 := by
  have h := (vertexHeight_face i j m).1
  have h' := (vertexHeight_face i j (transposeMonoid m)).1
  change (vertexHeight i j m.val).toNat +
    (vertexHeight i j (transposeMonoid m).val).toNat = _
  simp only [vertexHeight, transposeMonoid, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Pi.neg_apply] at h h' ⊢
  omega

def powers (i j : I) : Multiplicative M →* Polynomial ℂ where
  toFun m := Polynomial.X ^ height i j m.toAdd
  map_one' := by
    change Polynomial.X ^ height i j 0 = (1 : Polynomial ℂ)
    rw [map_zero, pow_zero]
  map_mul' m n := by
    change Polynomial.X ^ height i j (m.toAdd + n.toAdd) = (_ : Polynomial ℂ)
    rw [map_add, pow_add]

def evaluate (i j : I) : DiagonalToric.Ring ℂ I →+* Polynomial ℂ :=
  (AddMonoidAlgebra.lift ℂ (Polynomial ℂ) M (powers i j)).toRingHom

theorem evaluate_single (i j : I) (m : M) (r : ℂ) :
    evaluate i j (single m r) = Polynomial.C r * Polynomial.X ^ height i j m := by
  change AddMonoidAlgebra.lift ℂ (Polynomial ℂ) M (powers i j) (single m r) = _
  rw [lift_single, Polynomial.C_mul']
  rfl

theorem evaluate_forward (hij : i ≠ j) : evaluate i j (entry ℂ i j) = 1 := by
  rw [entry, coordinate, evaluate_single]
  simp [height, vertexHeight, generator, weight, hij, hij.symm]

theorem evaluate_reverse (hij : i ≠ j) : evaluate i j (entry ℂ j i) = Polynomial.X ^ 4 := by
  rw [entry, coordinate, evaluate_single]
  simp [height, vertexHeight, generator, weight, hij, hij.symm]

theorem evaluate_diagonal (i j a : I) : evaluate i j (entry ℂ a a) = Polynomial.X ^ 2 := by
  rw [entry, coordinate, evaluate_single]
  simp [height, vertexHeight, generator, weight]

theorem evaluate_zero (i j : I) (x : DiagonalToric.Ring ℂ I) :
    Polynomial.evalRingHom (0 : ℂ) (evaluate i j x) = vertexEval ℂ i j x := by
  rw [← sum_coeff_single x, Finsupp.sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [evaluate_single, vertexEval_single, map_mul, map_pow, Polynomial.coe_evalRingHom,
    Polynomial.eval_C, Polynomial.eval_X]
  have h := (vertexHeight_face i j m).1
  split
  · next he => simp [height, he]
  · next he =>
      have hn : height i j m ≠ 0 := by
        change (vertexHeight i j m.val).toNat ≠ 0
        omega
      rw [zero_pow hn]

variable (hij : i ≠ j)

def chartMap : Spec (.of (Polynomial ℂ)) ⟶ variety ℂ I :=
  specToProj (DiagonalToric.grades ℂ I) (entry ℂ i j) (entry_mem ℂ i j)
    (evaluate i j) (evaluate_forward hij)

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

private def laurent (i j : I) : DiagonalToric.Ring ℂ I →+* LaurentPolynomial ℂ :=
  Polynomial.toLaurent.comp (evaluate i j)

private def reversed (i j : I) : DiagonalToric.Ring ℂ I →+* LaurentPolynomial ℂ :=
  invert.toRingEquiv.toRingHom.comp ((laurent i j).comp (gradedTranspose ℂ).toRingHom)

private theorem laurent_single (i j : I) (m : M) (c : ℂ) :
    laurent i j (single m c) = LaurentPolynomial.C c * T (height i j m) := by
  rw [laurent, RingHom.comp_apply, evaluate_single, Polynomial.toLaurent_C_mul_X_pow]

include hij in
private theorem rescale (n : ℕ) (x : DiagonalToric.Ring ℂ I)
    (hx : x ∈ DiagonalToric.grades ℂ I n) :
    laurent i j x = reversed i j x * laurent i j (gradedTranspose ℂ (entry ℂ i j)) ^ n := by
  have hg : laurent i j (gradedTranspose ℂ (entry ℂ i j)) = T 4 := by
    rw [gradedTranspose_entry, laurent, RingHom.comp_apply, evaluate_reverse hij,
      Polynomial.toLaurent_X_pow]
    rfl
  rw [hg, ← sum_coeff_single x, Finsupp.sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hd : m.val.1 = n := hx m hm
  change laurent i j (single m _) = invert (laurent i j (gradedTranspose ℂ (single m _))) * _
  rw [gradedTranspose_single, laurent_single, laurent_single, map_mul, invert_C,
    invert_T, T_pow, mul_assoc, ← T_add]
  have h := height_transpose i j m
  congr 2
  omega

theorem overlap :
    projectiveLinePuncturedChart ℂ ≫ chartMap hij =
      (projectiveLineInversionIso ℂ).hom ≫ projectiveLinePuncturedChart ℂ ≫
        chartMap hij ≫ transpose ℂ := by
  have hf : laurent i j (entry ℂ i j) = 1 := by
    rw [laurent, RingHom.comp_apply, evaluate_forward hij, map_one]
  refine DiagonalTestCurve.overlap_of_rescale (chartMap hij) (laurent i j) (reversed i j) hf
    (DiagonalTestCurve.comp_chart (evaluate i j) (evaluate_forward hij)
      Polynomial.toLaurent _ hf (fun _ ↦ rfl)) ?_ (rescale hij)
  intro x
  change invert (laurent i j (gradedTranspose ℂ (gradedTranspose ℂ x))) = _
  rw [← GradedRingHom.comp_apply, gradedTranspose_twice, GradedRingHom.id_apply]

def curve : projectiveLine ℂ ⟶ variety ℂ I :=
  (DiagonalTestCurve.glueOpposites (chartMap hij) (overlap hij)).val

@[reassoc]
theorem x_curve : projectiveLineXChart ℂ ≫ curve hij = chartMap hij :=
  (DiagonalTestCurve.glueOpposites (chartMap hij) (overlap hij)).property (projectiveLineXIndex ℂ)

@[reassoc]
theorem y_curve : projectiveLineYChart ℂ ≫ curve hij = chartMap hij ≫ transpose ℂ :=
  (DiagonalTestCurve.glueOpposites (chartMap hij) (overlap hij)).property (projectiveLineYIndex ℂ)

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

theorem zero_section :
    projectiveLineZeroSection ℂ ≫ curve hij = vertex ℂ hij := by
  rw [projectiveLineZeroSection, Category.assoc, x_curve]
  exact DiagonalTestCurve.comp_chart (evaluate i j) (evaluate_forward hij)
    (Polynomial.evalRingHom (0 : ℂ)) (vertexEval ℂ i j) (vertexEval_entry ℂ hij)
    (evaluate_zero i j)

theorem infinity_section :
    (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℂ))) ≫ projectiveLineYChart ℂ) ≫
      curve hij = vertex ℂ hij.symm := by
  rw [Category.assoc, y_curve, ← Category.assoc, ← x_curve hij, ← Category.assoc,
    ← projectiveLineZeroSection, zero_section, vertex_transpose]

theorem zero :
    curve hij (projectiveLineZero ℂ) = vertex ℂ hij (default : Spec (.of ℂ)) := by
  rw [← projectiveLineZeroSection_apply_unique]
  exact congrArg (fun f : Spec (.of ℂ) ⟶ variety ℂ I ↦ f default) (zero_section hij)

theorem infinity :
    curve hij (projectiveLineInfinity ℂ) = vertex ℂ hij.symm (default : Spec (.of ℂ)) := by
  have he : Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℂ)))
      (default : Spec (.of ℂ)) = affineLineOrigin ℂ := by
    apply PrimeSpectrum.ext
    change Ideal.comap (Polynomial.evalRingHom (0 : ℂ)) (⊥ : Ideal ℂ) =
      Ideal.span {(Polynomial.X : Polynomial ℂ)}
    rw [← RingHom.ker_eq_comap_bot, Polynomial.ker_evalRingHom]
    simp
  rw [projectiveLineInfinity, ← he]
  exact congrArg (fun f : Spec (.of ℂ) ⟶ variety ℂ I ↦ f default) (infinity_section hij)

end HodgeConjecture.DiagonalVertexCurve
