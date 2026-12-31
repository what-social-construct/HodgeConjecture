module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic

/-!
# Separating contractions of the affine plane

The maps from affine three-space to the plane indexed by t send
(x,y,z) to ((z-t)x,(z-t)y). For s ≠ t one slice at z = t splits
the map indexed by s and contracts the map indexed by t to the origin.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.AffinePlaneContraction

open AlgebraicGeometry CategoryTheory Polynomial

local notation "R" => Polynomial (Polynomial ℂ)
local notation "S" => Polynomial R

abbrev plane := Spec (.of R)
abbrev space := Spec (.of S)

private def coeff : ℂ →+* R := C.comp C

private def pair {A : Type} [CommRing A] (f : ℂ →+* A) (u v : A) : R →+* A :=
  eval₂RingHom (eval₂RingHom f u) v

private def stretch (a : ℂ) : R →+* R :=
  pair coeff (coeff a * C X) (coeff a * X)

private def scaleHom (t : ℂ) : R →+* S :=
  pair (C.comp coeff) ((X - C (coeff t)) * C (C X)) ((X - C (coeff t)) * C X)

private def sliceHom (s t : ℂ) : S →+* R :=
  eval₂RingHom (stretch (t - s)⁻¹) (coeff t)

private theorem slice_scale (s t a : ℂ) :
    (sliceHom s t).comp (scaleHom a) = stretch ((t - a) * (t - s)⁻¹) := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext
    · intro c
      simp [scaleHom, sliceHom, stretch, pair, coeff]
    · simp only [RingHom.comp_apply, scaleHom, stretch, pair, coe_eval₂RingHom, eval₂_C,
        eval₂_X, map_mul, map_sub]
      simp [sliceHom, stretch, pair, coeff, mul_assoc]
  · simp only [RingHom.comp_apply, scaleHom, stretch, pair, coe_eval₂RingHom, eval₂_X,
      map_mul, map_sub]
    simp [sliceHom, stretch, pair, coeff, mul_assoc]

private theorem stretch_one : stretch 1 = RingHom.id R := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext <;> simp [stretch, pair, coeff]
  · simp [stretch, pair]

private theorem stretch_zero : stretch 0 = coeff.comp (pair (RingHom.id ℂ) 0 0) := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext <;> simp [stretch, pair]
  · simp [stretch, pair]

/-- Structure morphism of the plane over ℂ. -/
@[no_expose] def point : plane ⟶ Spec (.of ℂ) := Spec.map (CommRingCat.ofHom coeff)

/-- The origin of the affine plane. -/
@[no_expose] def origin : Spec (.of ℂ) ⟶ plane :=
  Spec.map (CommRingCat.ofHom (pair (RingHom.id ℂ) 0 0))

/-- Scale both plane coordinates by the difference between the third coordinate and t. -/
@[no_expose] def scale (t : ℂ) : space ⟶ plane :=
  Spec.map (CommRingCat.ofHom (scaleHom t))

/-- Insert z = t and scale both plane coordinates by the inverse of t − s. -/
@[no_expose] def slice (s t : ℂ) : plane ⟶ space :=
  Spec.map (CommRingCat.ofHom (sliceHom s t))

theorem slice_scale_left (s t : ℂ) (h : s ≠ t) :
    slice s t ≫ scale s = 𝟙 plane := by
  unfold slice scale plane
  rw [← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  change (sliceHom s t).comp (scaleHom s) = RingHom.id R
  rw [slice_scale, mul_inv_cancel₀ (sub_ne_zero.mpr h.symm), stretch_one]

theorem slice_scale_right (s t : ℂ) : slice s t ≫ scale t = point ≫ origin := by
  unfold slice scale point origin
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  change (sliceHom s t).comp (scaleHom t) = coeff.comp (pair (RingHom.id ℂ) 0 0)
  rw [slice_scale, sub_self, zero_mul, stretch_zero]

end HodgeConjecture.AffinePlaneContraction
