module

public import HodgeConjecture.Geometry.DiagonalVertexCurve
public import HodgeConjecture.CommutativeAlgebra.PolynomialSquare
public import HodgeConjecture.Geometry.ProjectiveLinePoints
public import HodgeConjecture.Geometry.ProjectiveLineProper
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Finiteness of the vertex curve

The diagonal coordinate is t². The corresponding affine ring map is
therefore finite, including in the two-label case where t itself may
be missing. Local quasi-finiteness then combines with properness.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace HodgeConjecture.DiagonalVertexCurve

open AlgebraicGeometry CategoryTheory ProjectiveToric DiagonalWeights DiagonalToric
open MonomialChart AddMonoidAlgebra

variable {I : Type} [DecidableEq I] {i j : I} (hij : i ≠ j)

/-- All these compactifications pass through the torus identity. -/
def unitParameter : Spec (.of ℂ) ⟶ projectiveLine ℂ :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (1 : ℂ))) ≫ projectiveLineXChart ℂ

theorem unit_ne_generic :
    unitParameter (default : Spec (.of ℂ)) ≠ genericPoint (projectiveLine ℂ) := by
  intro h
  rw [← projectiveLineXChart_genericPoint_eq] at h
  have he := projectiveLineXChart_base_injective h
  rw [genericPoint_eq_bot_of_affine] at he
  have hI := congrArg PrimeSpectrum.asIdeal he
  change Ideal.comap (Polynomial.evalRingHom (1 : ℂ)) (⊥ : Ideal ℂ) = ⊥ at hI
  have hm : Polynomial.X - Polynomial.C (1 : ℂ) ∈
      Ideal.comap (Polynomial.evalRingHom (1 : ℂ)) (⊥ : Ideal ℂ) := by
    rw [Ideal.mem_comap, Ideal.mem_bot]
    simp
  rw [hI, Ideal.mem_bot] at hm
  exact Polynomial.X_sub_C_ne_zero _ hm

private theorem unit_evaluation (a b : I) (x : DiagonalToric.Ring ℂ I) :
    Polynomial.evalRingHom (1 : ℂ) (evaluate a b x) =
      Polynomial.evalRingHom (1 : ℂ) (evaluate i j x) := by
  rw [← sum_coeff_single x, Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [evaluate_single]

theorem unit_eq {a b : I} (hab : a ≠ b) :
    unitParameter ≫ curve hij = unitParameter ≫ curve hab := by
  let φ := (Polynomial.evalRingHom (1 : ℂ)).comp (evaluate i j)
  have hc : φ (entry ℂ i j) = 1 := by
    unfold φ
    rw [RingHom.comp_apply, evaluate_forward hij, map_one]
  have hd : φ (entry ℂ a b) = 1 := by
    unfold φ
    rw [RingHom.comp_apply, ← unit_evaluation a b, evaluate_forward hab, map_one]
  rw [unitParameter, Category.assoc, Category.assoc, x_curve, x_curve]
  unfold chartMap
  rw [DiagonalTestCurve.comp_chart (evaluate i j) (evaluate_forward hij)
    (Polynomial.evalRingHom (1 : ℂ)) φ hc (fun _ ↦ rfl),
    DiagonalTestCurve.comp_chart (evaluate a b) (evaluate_forward hab)
      (Polynomial.evalRingHom (1 : ℂ)) φ hd (unit_evaluation a b)]
  exact specToProj_rescale _ _ _ _ _ φ φ hc hd (fun _ _ _ ↦ by rw [hd, one_pow, mul_one])

theorem evaluation_finite :
    (evaluateAway (DiagonalToric.grades ℂ I) (entry ℂ i j)
      (evaluate i j) (evaluate_forward hij)).Finite := by
  let s := generator weight (i,j)
  let φ := Polynomial.eval₂RingHom (algebraMap ℂ (DiagonalToric.Ring ℂ I)) (entry ℂ i i)
  have he : (evaluate i j).comp φ = PolynomialSquare.squareHom ℂ := by
    apply Polynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, PolynomialSquare.squareHom_C]
      change evaluate i j (Polynomial.eval₂ _ (entry ℂ i i) (Polynomial.C c)) = _
      rw [Polynomial.eval₂_C]
      change evaluate i j (single 0 c) = _
      rw [evaluate_single, map_zero, pow_zero, mul_one]
    · rw [RingHom.comp_apply, PolynomialSquare.squareHom_X]
      change evaluate i j (Polynomial.eval₂ _ (entry ℂ i i) Polynomial.X) = _
      rw [Polynomial.eval₂_X, evaluate_diagonal]
  change (MonomialChart.lift (degree weight) ℂ s (evaluate i j) (evaluate_forward hij)).Finite
  refine RingHom.Finite.of_comp_finite (f := normalize (degree weight) ℂ s rfl) ?_
  have hl : (MonomialChart.lift (degree weight) ℂ s (evaluate i j) (evaluate_forward hij)).comp
      (normalize (degree weight) ℂ s rfl) = evaluate i j :=
    RingHom.ext (lift_normalize (degree weight) ℂ s rfl (evaluate i j) (evaluate_forward hij))
  rw [hl]
  exact RingHom.Finite.of_comp_finite (f := φ) (he.symm ▸ PolynomialSquare.squareHom_finite ℂ)

theorem chart_locallyQuasiFinite : LocallyQuasiFinite (chartMap hij) := by
  let φ := evaluateAway (DiagonalToric.grades ℂ I) (entry ℂ i j)
    (evaluate i j) (evaluate_forward hij)
  have : IsFinite (Spec.map (CommRingCat.ofHom φ)) := by
    rw [IsFinite.SpecMap_iff]
    exact evaluation_finite hij
  change LocallyQuasiFinite (Spec.map (CommRingCat.ofHom φ) ≫
    Proj.awayι _ _ (entry_mem ℂ i j) Nat.zero_lt_one)
  infer_instance

theorem curve_locallyQuasiFinite : LocallyQuasiFinite (curve hij) := by
  have := chart_locallyQuasiFinite hij
  refine IsZariskiLocalAtSource.of_openCover (projectiveLineOpenCover ℂ) fun t ↦ ?_
  rcases t with ⟨a⟩
  cases a
  · change LocallyQuasiFinite (projectiveLineXChart ℂ ≫ curve hij)
    rwa [x_curve]
  · change LocallyQuasiFinite (projectiveLineYChart ℂ ≫ curve hij)
    rw [y_curve]
    change LocallyQuasiFinite (chartMap hij ≫ (transposeIso ℂ).hom)
    infer_instance

theorem curve_finite [Finite I] :
    IsFinite (curve hij) := by
  have ht : IsProper (structureMap (weight (I := I)) ℂ) := proper _ _
  have hc : IsProper (curve hij ≫ structureMap weight ℂ) := by
    rw [curve_over]
    infer_instance
  have hp : IsProper (curve hij) := IsProper.of_comp _ (structureMap weight ℂ)
  have := curve_locallyQuasiFinite hij
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

end HodgeConjecture.DiagonalVertexCurve
