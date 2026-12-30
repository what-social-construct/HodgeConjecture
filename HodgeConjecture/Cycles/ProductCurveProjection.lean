module

public import HodgeConjecture.Cycles.ProperCurveFinite
public import HodgeConjecture.Geometry.ProjectiveLineProduct
public import HodgeConjecture.Geometry.ProjectiveLineProperties
public import Mathlib.AlgebraicGeometry.Fiber

@[expose] public section

/-!
# Dominant projections of curves in a product of projective lines

Above a closed point of the first factor, projection to the second factor
is finite by base change of the residue field extension. Thus a point with
both coordinates closed is itself closed. The generic point of an integral
curve cannot map to such a point under a closed immersion.
-/

set_option autoImplicit false

namespace HodgeConjecture.SchemeCycles

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section Product

variable {k : Type u} [Field k] {P X Y : Scheme.{u}} {p : P ⟶ X} {q : P ⟶ Y}
  {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of k)} [LocallyOfFiniteType f]

/-- On the fiber of the first projection over a closed point, the second
projection is a base change of a finite field extension. -/
theorem isFinite_fiber_projection (h : IsPullback p q f g) {x : X}
    (hx : IsClosed ({x} : Set X)) : IsFinite (p.fiberι x ≫ q) := by
  have := isClosed_singleton_iff_isClosedImmersion.mp hx
  have hf : IsFinite (X.fromSpecResidueField x ≫ f) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  exact MorphismProperty.of_isPullback (P := @IsFinite)
    ((IsPullback.of_hasPullback p (X.fromSpecResidueField x)).paste_horiz h.flip).flip hf

/-- A point over two closed points of the factors is closed. The residue
fields of the two coordinates may be nontrivial extensions of the base. -/
theorem isClosed_singleton_of_closed_coordinates (h : IsPullback p q f g) (z : P)
    (hx : IsClosed ({p z} : Set X)) (hy : IsClosed ({q z} : Set Y)) :
    IsClosed ({z} : Set P) := by
  have : IsClosedImmersion (p.fiberι (p z)) := by
    apply IsClosedImmersion.of_isPreimmersion
    rw [p.range_fiberι]
    exact hx.preimage p.continuous
  let r := p.fiberι (p z) ≫ q
  have : IsFinite r := isFinite_fiber_projection h hx
  let s : Set (p.fiber (p z)) := r ⁻¹' {q z}
  have hs : IsClosed s := hy.preimage r.continuous
  have : DiscreteTopology s := isDiscrete_iff_discreteTopology.mp
    (r.isDiscrete_preimage_singleton (q z))
  let w : s := ⟨p.asFiber z, by
    change q (p.fiberι (p z) (p.asFiber z)) = q z
    rw [Scheme.Hom.fiberι_asFiber]⟩
  have hw := hs.isClosedMap_subtype_val _ (isClosed_singleton (x := w))
  rw [Set.image_singleton] at hw
  have hz := (p.fiberι (p z)).isClosedMap _ hw
  rw [Set.image_singleton] at hz
  change IsClosed ({p.fiberι (p z) (p.asFiber z)} : Set P) at hz
  rwa [Scheme.Hom.fiberι_asFiber] at hz

end Product

private theorem closed_image_of_not_dominant {C Y : Scheme.{u}}
    [IsIntegral C] [IsIntegral Y] (f : C ⟶ Y) (hY : topologicalKrullDim Y = 1)
    (hf : ¬IsDominant f) : IsClosed ({f (genericPoint C)} : Set Y) := by
  apply isClosed_singleton_of_curve_ne_genericPoint hY.le
  intro he
  apply hf
  rw [isDominant_iff, denseRange_iff_closure_range]
  apply Set.eq_univ_of_forall
  intro y
  exact (genericPoint_specializes y).mem_closed isClosed_closure
    (subset_closure ⟨genericPoint C, he⟩)

/-- An integral curve in the product of two projective lines dominates at
least one of the factors, over any base field. -/
theorem dominant_projectiveLineProduct_projection (k : Type u) [Field k]
    {C : Scheme.{u}} [IsIntegral C] (j : C ⟶ projectiveLineProduct k)
    [IsClosedImmersion j] (hC : topologicalKrullDim C = 1) :
    IsDominant (j ≫ projectiveLineProductFst k) ∨
      IsDominant (j ≫ projectiveLineProductSnd k) := by
  by_contra! h
  have hx := closed_image_of_not_dominant _ (topologicalKrullDim_projectiveLine k) h.1
  have hy := closed_image_of_not_dominant _ (topologicalKrullDim_projectiveLine k) h.2
  have hz := isClosed_singleton_of_closed_coordinates
    (IsPullback.of_hasPullback (projectiveLine k ↘ Spec (.of k))
      (projectiveLine k ↘ Spec (.of k))) (j (genericPoint C)) hx hy
  have hc : IsClosed ({genericPoint C} : Set C) := by
    rw [j.isClosedEmbedding.isClosed_iff_image_isClosed, Set.image_singleton]
    exact hz
  have hd := genericPoint_height_eq_topologicalKrullDim C
  rw [Scheme.height_of_isClosed hc, hC] at hd
  exact zero_ne_one hd

end HodgeConjecture.SchemeCycles
