module

public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Recognizing a scheme pullback using a chosen family of charts

The charts on the source may be given by explicit affine models.
Their universal properties provide the comparison with the canonical
pullbacks of a cover.
-/

@[expose] public section

set_option autoImplicit false

namespace HodgeConjecture.LocalPullback

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/-- If the inverse image of each chart of `X` is the corresponding
base change of `Y`, then `W` is the base change of `Y` to `X`. -/
theorem of_cover {W X Y Z : Scheme.{u}}
    (F : W ⟶ X) (G : W ⟶ Y) (H : X ⟶ Z) (J : Y ⟶ Z)
    (C : X.OpenCover.{u}) (V : C.I₀ → Scheme.{u})
    (i : ∀ t, V t ⟶ W) (p : ∀ t, V t ⟶ C.X t)
    (hi : ∀ t, IsPullback (p t) (i t) (C.f t) F)
    (hp : ∀ t, IsPullback (p t) (i t ≫ G) (C.f t ≫ H) J) :
    IsPullback F G H J := by
  apply Scheme.isPullback_of_openCover F G H J C
  intro t
  change IsPullback (pullback.snd F (C.f t)) (pullback.fst F (C.f t) ≫ G) _ _
  refine (hp t).of_iso (hi t).flip.isoPullback (.refl _) (.refl _) (.refl _)
    ?_ ?_ (by simp) (by simp)
  · rw [Iso.refl_hom, Category.comp_id, IsPullback.isoPullback_hom_snd]
  · rw [Iso.refl_hom, Category.comp_id, IsPullback.isoPullback_hom_fst_assoc]

end HodgeConjecture.LocalPullback

end
