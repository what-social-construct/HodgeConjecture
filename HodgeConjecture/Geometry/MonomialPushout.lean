module

public import HodgeConjecture.Geometry.MonomialChart
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Algebra.MonoidAlgebra.Lift

/-!
# Base change on degree-one monomial charts

A map out of a monomial chart over S is determined by its coefficient
map and its values on the normalized monomials. This gives the pushout
square for an arbitrary change of coefficient ring R → S.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.MonomialChart

open AddMonoidAlgebra CategoryTheory CategoryTheory.Limits

universe u

variable {M : Type u} [AddCommMonoid M] (d : M →+ ℕ) (R : Type u) [CommRing R]
    (s : M) (hs : d s = 1)

/-- The coefficient map into the chart. -/
def scalar : R →+* chart d R s :=
  (normalize d R s hs).comp (algebraMap R (AddMonoidAlgebra R M))

theorem scalar_apply (r : R) : scalar d R s hs r = normalize d R s hs (single 0 r) := rfl

theorem normalize_factor (m : M) (r : R) :
    normalize d R s hs (single m r) =
      scalar d R s hs r * normalize d R s hs (single m 1) := by
  rw [scalar_apply, ← map_mul, single_mul_single, zero_add, mul_one]

variable {R} {S P : Type u} [CommRing S] [CommRing P]

private def extend (a : chart d R s →+* P) (b : S →+* P) : chart d S s →+* P :=
  let g := (a.comp (normalize d R s hs)).toMonoidHom.comp (AddMonoidAlgebra.of R M)
  lift d S s (liftNCRingHom b g (fun _ _ ↦ Commute.all _ _)) (by
    rw [liftNCRingHom_single, map_one, one_mul]
    change a (normalize d R s hs (single s 1)) = 1
    rw [normalize_coordinate, map_one])

private theorem extend_single (a : chart d R s →+* P) (b : S →+* P) (m : M) (r : S) :
    extend d s hs a b (normalize d S s hs (single m r)) =
      b r * a (normalize d R s hs (single m 1)) := by
  unfold extend
  rw [lift_normalize d S s hs, liftNCRingHom_single]
  rfl

private theorem extend_scalar (a : chart d R s →+* P) (b : S →+* P) (r : S) :
    extend d s hs a b (scalar d S s hs r) = b r := by
  rw [scalar_apply, extend_single]
  change b r * a (normalize d R s hs 1) = b r
  rw [map_one, map_one, mul_one]

variable (f : R →+* S) (i : chart d R s →+* chart d S s)
    (hi : ∀ x, i (normalize d R s hs x) = normalize d S s hs (mapRingHom M f x))

include hi in
theorem scalar_natural (r : R) : i (scalar d R s hs r) = scalar d S s hs (f r) := by
  rw [scalar_apply, hi, mapRingHom_single, scalar_apply]

include hi in
private theorem extend_left (a : chart d R s →+* P) (b : S →+* P)
    (h : ∀ r, a (scalar d R s hs r) = b (f r)) :
    (extend d s hs a b).comp i = a := by
  apply hom_ext d R s hs
  intro m r
  rw [RingHom.comp_apply, hi, mapRingHom_single, extend_single,
    normalize_factor d R s hs m r, map_mul, h]

include hi in
private theorem extend_unique (a : chart d R s →+* P) (b : S →+* P)
    (c : chart d S s →+* P) (ha : ∀ x, c (i x) = a x)
    (hb : ∀ r, c (scalar d S s hs r) = b r) :
    c = extend d s hs a b := by
  apply hom_ext d S s hs
  intro m r
  rw [extend_single, normalize_factor d S s hs m r, map_mul, hb, ← ha,
    hi, mapRingHom_single, map_one]

include hi in
/-- The degree-one chart commutes with arbitrary base change on coefficients. -/
theorem chartPushout :
    IsPushout (CommRingCat.ofHom (scalar d R s hs)) (CommRingCat.ofHom f)
      (CommRingCat.ofHom i) (CommRingCat.ofHom (scalar d S s hs)) where
  w := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (scalar_natural d s hs f i hi)
  isColimit' := by
    refine ⟨PushoutCocone.isColimitAux' _ (fun c ↦ ?_)⟩
    let a : chart d R s →+* c.pt := c.inl.hom
    let b : S →+* c.pt := c.inr.hom
    have h (r : R) : a (scalar d R s hs r) = b (f r) :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom c.condition) r
    refine ⟨CommRingCat.ofHom (extend d s hs a b), ?_, ?_, ?_⟩
    · exact CommRingCat.hom_ext (extend_left d s hs f i hi a b h)
    · exact CommRingCat.hom_ext (RingHom.ext (extend_scalar d s hs a b))
    · intro m ha hb
      exact CommRingCat.hom_ext (extend_unique d s hs f i hi a b m.hom
        (fun x ↦ DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ha) x)
        (fun r ↦ DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hb) r))

end HodgeConjecture.MonomialChart

end
