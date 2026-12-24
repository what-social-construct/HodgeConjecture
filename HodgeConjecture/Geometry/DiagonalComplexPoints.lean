module

public import HodgeConjecture.Geometry.DiagonalTranspose
public import HodgeConjecture.Geometry.MonomialBaseChange
public import HodgeConjecture.Geometry.ComplexPointsFunctoriality

/-!
# Complex points of the rational diagonal toric variety

Change coefficients on the original projective model. Its analytic
points have a continuous map to the rational scheme's Zariski space.
Exchanging the two labels commutes with this map. No smoothness
assumption on the toric boundary is needed.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.DiagonalToric

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra HomogeneousLocalization
open DiagonalWeights ProjectiveToric

variable {I : Type} [DecidableEq I]

theorem transpose_over (k : Type) [Field k] :
    transpose k ≫ structureMap (weight (I := I)) k = structureMap weight k := by
  unfold transpose structureMap
  refine (Proj.mapAffineOpenCover _ (transpose_irrelevant_le k)).openCover.hom_ext _ _ fun t ↦ ?_
  simp only [Scheme.AffineOpenCover.openCover_f, Proj.mapAffineOpenCover_f,
    Proj.awayι_comp_map_assoc _ _ t.1.2 _ t.2.2, Category.assoc,
    Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  congr 1
  ext r
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    fromZeroRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Away.map, HomogeneousLocalization.map_mk]
  rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
  congr 1
  · change gradedTranspose k (single 0 r) = single 0 r
    rw [gradedTranspose_single, map_zero]
  · exact Subtype.ext (map_one (gradedTranspose k))

/-- Projection from the complex model to the original rational one. -/
def rationalProjection (I : Type) [DecidableEq I] : variety ℂ I ⟶ variety ℚ I :=
  MonomialAction.projMap (degree weight) (algebraMap ℚ ℂ) 1

theorem complex_isPullback (I : Type) [DecidableEq I] :
    IsPullback (rationalProjection I) (structureMap weight ℂ) (structureMap weight ℚ)
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℂ))) :=
  MonomialAction.isPullback (degree weight) (generator (weight (I := I))) (fun _ ↦ rfl)
    (exists_coordinate weight ℚ) (algebraMap ℚ ℂ)

theorem transpose_rationalProjection :
    transpose ℂ ≫ rationalProjection I = rationalProjection I ≫ transpose ℚ := by
  unfold transpose rationalProjection MonomialAction.projMap
  rw [← Proj.map_comp, ← Proj.map_comp]
  congr 1
  apply GradedRingHom.ext
  intro x
  rw [← sum_coeff_single x, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [GradedRingHom.comp_apply, GradedRingHom.comp_apply, MonomialAction.gradedMap_single,
    gradedTranspose_single, gradedTranspose_single, MonomialAction.gradedMap_single]
  simp

abbrev Point (I : Type) [DecidableEq I] :=
  Scheme.ComplexPoints (structureMap (weight (I := I)) ℂ)

def pointTranspose (p : Point I) : Point I :=
  Scheme.ComplexPoints.map (transpose ℂ) (transpose_over ℂ) p

theorem continuous_pointTranspose : Continuous (pointTranspose (I := I)) :=
  Scheme.ComplexPoints.continuous_map (transpose ℂ) (transpose_over ℂ)

theorem pointTranspose_twice (p : Point I) : pointTranspose (pointTranspose p) = p := by
  apply Scheme.ComplexPoints.ext
  change (p.hom ≫ transpose ℂ) ≫ transpose ℂ = p.hom
  rw [Category.assoc, transpose_twice, Category.comp_id]

/-- Analytic support is tested at the image of the unique point of Spec ℂ. -/
def rationalPointImage (p : Point I) : variety ℚ I :=
  (p.hom ≫ rationalProjection I) (default : Spec (.of ℂ))

theorem continuous_rationalPointImage : Continuous (rationalPointImage (I := I)) := by
  apply continuous_def.mpr
  intro U hU
  let V := rationalProjection I ⁻¹ᵁ (⟨U,hU⟩ : (variety ℚ I).Opens)
  have he : rationalPointImage ⁻¹' U = {p : Point I | p.Mem V} := by
    ext p
    exact (Scheme.ComplexPoints.mem_iff (p := p) (U := V) (default : Spec (.of ℂ))).symm
  rw [he]
  exact Scheme.ComplexPoints.isOpen_setOf_mem V

theorem rationalPointImage_transpose (p : Point I) :
    rationalPointImage (pointTranspose p) = transpose ℚ (rationalPointImage p) := by
  change ((p.hom ≫ transpose ℂ) ≫ rationalProjection I) _ =
    ((p.hom ≫ rationalProjection I) ≫ transpose ℚ) _
  rw [Category.assoc, transpose_rationalProjection, Category.assoc]

end HodgeConjecture.DiagonalToric
