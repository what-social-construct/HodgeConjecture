module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Fibers of closed subschemes of a relative square

A cartesian square gives the corresponding square for the two-fold
product. In particular, a closed subscheme of a relative square has
closed fibers in the base change of the second factor.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ProductFiber

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

variable {A B S R T : Scheme.{u}}

/-- Base change of a self-product, with its structural map given by
the first projection. -/
theorem square {g : B ⟶ A} {q : B ⟶ R} {p : A ⟶ S} {b : R ⟶ S}
    (h : IsPullback g q p b) :
    ∃ m : pullback q q ⟶ pullback p p,
      IsPullback m (pullback.fst q q ≫ q) (pullback.fst p p ≫ p) b := by
  let m := pullback.map q q p p g g b h.w.symm h.w.symm
  have hm : IsPullback m (pullback.snd q q) (pullback.snd p p) g := by
    refine IsPullback.of_right ?_ (by simp [m]) (IsPullback.of_hasPullback p p)
    rw [show m ≫ pullback.fst p p = pullback.fst q q ≫ g by simp [m], h.w]
    exact (IsPullback.of_hasPullback q q).paste_horiz h
  refine ⟨m, ?_⟩
  rw [pullback.condition, pullback.condition (f := p)]
  exact hm.paste_vert h

/-- A fiber over a point of the first factor embeds as a closed
subscheme of the second factor over that point's residue field. -/
theorem closed_fiber {p : A ⟶ S} (j : T ⟶ pullback p p) [IsClosedImmersion j]
    (x : A) {g : B ⟶ A} {q : B ⟶ Spec (A.residueField x)}
    (h : IsPullback g q p (A.fromSpecResidueField x ≫ p)) :
    ∃ i : (j ≫ pullback.fst p p).fiber x ⟶ B, IsClosedImmersion i ∧
      i ≫ q = (j ≫ pullback.fst p p).fiberToSpecResidueField x := by
  let a := A.fromSpecResidueField x
  let m : B ⟶ pullback p p := pullback.lift (q ≫ a) g (by rw [Category.assoc]; exact h.w.symm)
  have hm : IsPullback m q (pullback.fst p p) a := by
    refine IsPullback.of_right ?_ (by simp [m]) (IsPullback.of_hasPullback p p).flip
    rw [show m ≫ pullback.snd p p = g by simp [m]]
    exact h
  let t := j ≫ pullback.fst p p
  have he : (t.fiberι x ≫ j) ≫ pullback.fst p p = t.fiberToSpecResidueField x ≫ a := by
    rw [Category.assoc]
    exact t.fiber_fac x
  let i := hm.lift _ _ he
  have hi : i ≫ q = t.fiberToSpecResidueField x := hm.lift_snd _ _ _
  refine ⟨i, ?_, hi⟩
  have hs : IsPullback (t.fiberι x) i j m := by
    refine IsPullback.of_bot ?_ (hm.lift_fst _ _ he).symm hm
    rw [hi]
    exact IsPullback.of_hasPullback t a
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hs inferInstance

end HodgeConjecture.ProductFiber
