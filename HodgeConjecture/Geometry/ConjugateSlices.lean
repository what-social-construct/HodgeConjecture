module

public import HodgeConjecture.Geometry.AffinePlaneContraction
public import HodgeConjecture.Geometry.AffineSpaceBaseChange
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation

/-!
# Two lifts of a slice over a smaller field

Write W for affine three-space and T for affine four-space. Given a
field endomorphism σ moving t, the two lifts W → T have identical
coordinates and differ only on constants. Composing with the scaling
map (x,w) ↦ (w−t)x gives the identity on one lift and a map through
the origin on the other. All maps are morphisms of schemes. The
second lift need not be a morphism over ℂ.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.ConjugateSlices

open AlgebraicGeometry CategoryTheory Polynomial
open AffinePlaneContraction (space)
open AffineSpaceBaseChange (affine projection)

local notation "R" => Polynomial (Polynomial (Polynomial ℂ))
local notation "T" => MvPolynomial (Fin 4) ℂ

private def coeff : ℂ →+* R := C.comp (C.comp C)

private def triple {A : Type} [CommRing A] (f : ℂ →+* A) (x y z : A) : R →+* A :=
  eval₂RingHom (eval₂RingHom (eval₂RingHom f x) y) z

private def contractHom (t : ℂ) : R →+* T :=
  let g : T := MvPolynomial.X 3 - MvPolynomial.C t
  triple MvPolynomial.C (g * MvPolynomial.X 0) (g * MvPolynomial.X 1) (g * MvPolynomial.X 2)

private def liftHom (ρ : ℂ →+* ℂ) (s t : ℂ) : T →+* R :=
  let a := coeff (s - t)⁻¹
  MvPolynomial.eval₂Hom (coeff.comp ρ)
    ![a * C (C X), a * C X, a * X, coeff s]

private theorem lift_contract_id (s t : ℂ) (h : s ≠ t) :
    (liftHom (RingHom.id ℂ) s t).comp (contractHom t) = RingHom.id R := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext
      · intro x
        simp [contractHom, liftHom, triple, coeff]
      · simp only [contractHom, triple, RingHom.comp_apply, coe_eval₂RingHom,
          eval₂_C, eval₂_X, map_mul, map_sub, RingHom.id_apply]
        simp [liftHom, ← map_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr h)]
    · simp only [contractHom, triple, RingHom.comp_apply, coe_eval₂RingHom,
        eval₂_C, eval₂_X, map_mul, map_sub, RingHom.id_apply]
      simp [liftHom, ← map_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr h)]
  · simp only [contractHom, triple, RingHom.comp_apply, coe_eval₂RingHom,
      eval₂_X, map_mul, map_sub, RingHom.id_apply]
    simp [liftHom, ← map_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr h)]

private theorem lift_contract_origin (σ : ℂ →+* ℂ) (t : ℂ) :
    (liftHom σ (σ t) t).comp (contractHom t) = coeff.comp (triple σ 0 0 0) := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext
      · intro x
        simp [contractHom, liftHom, triple, -MvPolynomial.coe_eval₂Hom]
      · simp [contractHom, liftHom, triple, -MvPolynomial.coe_eval₂Hom]
    · simp [contractHom, liftHom, triple, -MvPolynomial.coe_eval₂Hom]
  · simp [contractHom, liftHom, triple, -MvPolynomial.coe_eval₂Hom]

private theorem lift_agree {k : Type} [Field k] (f : k →+* ℂ)
    (σ : ℂ →+* ℂ) (h : σ.comp f = f) (s t : ℂ) :
    (liftHom (RingHom.id ℂ) s t).comp (MvPolynomial.map f) =
      (liftHom σ s t).comp (MvPolynomial.map f) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [liftHom, show σ (f a) = f a from DFunLike.congr_fun h a]
  · intro i
    simp [liftHom]

/-- Multiply three coordinates by the translated fourth coordinate. -/
@[no_expose] def contract (t : ℂ) : affine ℂ ⟶ space :=
  Spec.map (CommRingCat.ofHom (contractHom t))

/-- A slice at w = s, with the indicated action on constants. -/
@[no_expose] def lift (ρ : ℂ →+* ℂ) (s t : ℂ) : space ⟶ affine ℂ :=
  Spec.map (CommRingCat.ofHom (liftHom ρ s t))

@[no_expose] def point : space ⟶ Spec (.of ℂ) := Spec.map (CommRingCat.ofHom coeff)

@[no_expose] def origin (σ : ℂ →+* ℂ) : Spec (.of ℂ) ⟶ space :=
  Spec.map (CommRingCat.ofHom (triple σ 0 0 0))

theorem lift_contract_left (s t : ℂ) (h : s ≠ t) :
    lift (RingHom.id ℂ) s t ≫ contract t = 𝟙 space := by
  unfold lift contract AffinePlaneContraction.space
  rw [← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact lift_contract_id s t h

theorem lift_contract_right (σ : ℂ →+* ℂ) (t : ℂ) :
    lift σ (σ t) t ≫ contract t = point ≫ origin σ := by
  unfold lift contract point origin
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact lift_contract_origin σ t

theorem lift_projection {k : Type} [Field k] (f : k →+* ℂ)
    (σ : ℂ →+* ℂ) (h : σ.comp f = f) (s t : ℂ) :
    lift (RingHom.id ℂ) s t ≫ projection f = lift σ s t ≫ projection f := by
  unfold lift projection
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact lift_agree f σ h s t

end HodgeConjecture.ConjugateSlices
