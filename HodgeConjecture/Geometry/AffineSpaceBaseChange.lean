module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Coefficient extension for affine four-space

Changing the field of coefficients preserves all four coordinate functions.
The universal property of polynomial evaluation gives the pushout of coordinate
rings and hence the cartesian square of schemes.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.AffineSpaceBaseChange

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

/-- Affine four-space over a field. -/
abbrev affine (k : Type) [Field k] := Spec (.of (MvPolynomial (Fin 4) k))

/-- The structure morphism induced by constant polynomials. -/
def structureMap (k : Type) [Field k] : affine k ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom C)

instance (k : Type) [Field k] : QuasiCompact (structureMap k) :=
  HasAffineProperty.iff_of_isAffine.mpr (by infer_instance)

instance (k : Type) [Field k] : QuasiSeparated (structureMap k) :=
  QuasiSeparated.of_quasiSeparatedSpace _

variable {k K : Type} [Field k] [Field K] (f : k →+* K)

/-- The projection induced by applying a field map to every coefficient. -/
def projection : affine K ⟶ affine k :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.map f))

private theorem coefficientPushout :
    IsPushout (CommRingCat.ofHom (C : k →+* MvPolynomial (Fin 4) k))
      (CommRingCat.ofHom f) (CommRingCat.ofHom (MvPolynomial.map f))
      (CommRingCat.ofHom C) where
  w := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (fun r ↦ map_C f r)
  isColimit' := by
    refine ⟨PushoutCocone.isColimitAux' _ (fun c ↦ ?_)⟩
    let a : MvPolynomial (Fin 4) k →+* c.pt := c.inl.hom
    let b : K →+* c.pt := c.inr.hom
    let e : MvPolynomial (Fin 4) K →+* c.pt := eval₂Hom b (fun i ↦ a (X i))
    have eC (r : K) : e (C r) = b r := eval₂Hom_C b (fun i ↦ a (X i)) r
    have eX (i : Fin 4) : e (X i) = a (X i) := eval₂Hom_X' b (fun j ↦ a (X j)) i
    have h (r : k) : a (C r) = b (f r) :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom c.condition) r
    refine ⟨CommRingCat.ofHom e, ?_, ?_, ?_⟩
    · apply CommRingCat.hom_ext
      change e.comp (MvPolynomial.map f) = a
      apply MvPolynomial.ringHom_ext
      · intro r
        rw [RingHom.comp_apply, map_C, eC, h]
      · intro i
        rw [RingHom.comp_apply, map_X, eX]
    · apply CommRingCat.hom_ext
      exact RingHom.ext eC
    · intro m ha hb
      apply CommRingCat.hom_ext
      change m.hom = e
      apply MvPolynomial.ringHom_ext
      · intro r
        have hb' : m.hom (C r) = b r :=
          DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hb) r
        exact hb'.trans (eC r).symm
      · intro i
        have ha' : m.hom (MvPolynomial.map f (X i)) = a (X i) :=
          DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ha) (X i)
        rw [map_X] at ha'
        exact ha'.trans (eX i).symm

/-- The affine space obtained by extending the field of coefficients is the base change. -/
theorem isPullback :
    IsPullback (projection f) (structureMap K) (structureMap k) (Spec.map (CommRingCat.ofHom f)) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (coefficientPushout f)

end HodgeConjecture.AffineSpaceBaseChange

end
