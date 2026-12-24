module

public import HodgeConjecture.Geometry.DiagonalVertexTangent
public import HodgeConjecture.Geometry.MonomialSmoothLift
public import HodgeConjecture.Geometry.SquareZeroLift

/-!
# A smoothness obstruction for the projective diagonal model

In the chart Xᵢⱼ = 1 the two products Xᵢₐ Xₐⱼ and Xᵢᵦ Xᵦⱼ agree.
There is a tangent evaluation taking the first pair to r, r and the
second to 0, 0. The equality cannot persist across the chosen square-zero
thickening. No presentation of the ideal of the chart is needed.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.DiagonalToric

open AlgebraicGeometry ProjectiveToric DiagonalWeights SquareZeroLift

variable {I : Type} [DecidableEq I]

/-- The structure map fails to be smooth as soon as four distinct
labels are available. This concerns the original projective model. -/
theorem not_smooth_of_four_labels {i j a b : I}
    (hij : i ≠ j) (hia : i ≠ a) (hja : j ≠ a)
    (hib : i ≠ b) (hjb : j ≠ b) (hab : a ≠ b) :
    ¬ Smooth (structureMap (weight (I := I)) ℂ) := by
  intro hs
  let φ := (Ideal.Quotient.mk J).comp scalar
  let t := vertexTangent φ r r_mul_r i j a
  obtain ⟨g,_,hg⟩ := MonomialChart.lift_evaluation_of_smooth (degree weight)
    (generator weight (i,j)) rfl hs scalar J ⟨2,square_zero⟩ t
    (vertexTangent_entry φ r r_mul_r hij a) (vertexTangent_zero φ r r_mul_r i j a)
  have ha₁ := (hg (entry ℂ i a)).trans (vertexTangent_left φ r r_mul_r hij hia hja)
  have ha₂ := (hg (entry ℂ a j)).trans (vertexTangent_right φ r r_mul_r hij hia hja)
  have hb₁ := (hg (entry ℂ i b)).trans
    (vertexTangent_left_other φ r r_mul_r hij hia hja hib hjb hab)
  have hb₂ := (hg (entry ℂ b j)).trans
    (vertexTangent_right_other φ r r_mul_r hij hia hja hib hjb hab)
  apply no_lift _ _ _ _ ha₁ ha₂ hb₁ hb₂
  rw [← map_mul, ← map_mul, path_relation ℂ i i a j, path_relation ℂ i i b j]

theorem not_smooth_of_four_embedding (e : Fin 4 ↪ I) :
    ¬ Smooth (structureMap (weight (I := I)) ℂ) :=
  not_smooth_of_four_labels (i := e 0) (j := e 1) (a := e 2) (b := e 3)
    (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
    (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))

end HodgeConjecture.DiagonalToric
