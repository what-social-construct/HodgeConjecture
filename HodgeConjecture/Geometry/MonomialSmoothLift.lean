module

public import HodgeConjecture.Geometry.MonomialBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# The infinitesimal lifting test on a normalized monomial chart

Smoothness of the projective structure map forces every evaluation
normalizing the chosen homogeneous coordinate to one to lift across
a nilpotent thickening of coefficient algebras.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.MonomialChart

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra

universe u

variable {M : Type u} [AddCommMonoid M] (d : M →+ ℕ) {k : Type u} [CommRing k]
    (s : M) (hs : d s = 1) {B : Type u} [CommRing B]

include hs in
theorem lift_evaluation_of_smooth (sm : Smooth (MonomialAction.toBase d k))
    (φ : k →+* B) (J : Ideal B) (hn : IsNilpotent J)
    (e : AddMonoidAlgebra k M →+* B ⧸ J)
    (he : e (single s 1) = 1)
    (hc : ∀ c : k, e (single 0 c) = Ideal.Quotient.mk J (φ c)) :
    ∃ g : AddMonoidAlgebra k M →+* B, g (single s 1) = 1 ∧
      ∀ x, Ideal.Quotient.mk J (g x) = e x := by
  have h : Smooth (MonomialAction.inclusion d k s hs ≫ MonomialAction.toBase d k) := by
    let _ := sm
    infer_instance
  rw [MonomialAction.inclusion_toBase] at h
  have hsmooth : (scalar d k s hs).Smooth :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mp h
  let _ : Algebra k (chart d k s) := (scalar d k s hs).toAlgebra
  let _ : Algebra k B := φ.toAlgebra
  let _ : Algebra.FormallySmooth k (chart d k s) :=
    (RingHom.smooth_def.mp hsmooth).1.toAlgebra
  let f : chart d k s →ₐ[k] B ⧸ J :=
    { lift d k s e he with
      commutes' := fun c ↦ by
        change lift d k s e he (scalar d k s hs c) = Ideal.Quotient.mk J (φ c)
        rw [scalar_apply, lift_normalize, hc] }
  let g := Algebra.FormallySmooth.lift J hn f
  refine ⟨g.toRingHom.comp (normalize d k s hs), ?_, ?_⟩
  · rw [RingHom.comp_apply, normalize_coordinate, map_one]
  · intro x
    change Ideal.Quotient.mk J (Algebra.FormallySmooth.lift J hn f (normalize d k s hs x)) = e x
    rw [Algebra.FormallySmooth.mk_lift]
    exact lift_normalize d k s hs e he x

end HodgeConjecture.MonomialChart
