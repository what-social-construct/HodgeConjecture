module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Idempotents

/-!
# Descent of a projector through a linear map

Given a projector e and a comparison f, the ambiguity in sending f x
to f (e x) is f (e (ker f)). Killing exactly this submodule in the
codomain gives a canonical projector on the resulting image. A further
measurement can ignore the ambiguity without admitting its own projector.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.ProjectorDescent

open LinearMap

variable {R V W N : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup N] [Module R N] (f : V →ₗ[R] W) (e : Module.End R V)

def ambiguity : Submodule R W := (ker f).map (f.comp e)

/-- The projected reading is well defined on the image exactly when the
measurement kills all ambiguities. Only the source has a projector here. -/
theorem le_ker_iff (T : W →ₗ[R] N) :
    ambiguity f e ≤ ker T ↔
      ∃! g : range f →ₗ[R] N, g.comp f.rangeRestrict = T.comp (f.comp e) := by
  constructor
  · intro h
    have hker : ker f.rangeRestrict ≤ ker (T.comp (f.comp e)) := by
      rw [ker_rangeRestrict]
      exact fun x hx ↦ h ⟨x, hx, rfl⟩
    let g := liftOfSurjective f.surjective_rangeRestrict ⟨_, hker⟩
    have hg : g.comp f.rangeRestrict = T.comp (f.comp e) :=
      LinearMap.ext fun _ ↦ equivOfSurjective_apply _ hker
    refine ⟨g, hg, fun g' hg' ↦ LinearMap.ext fun y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := f.surjective_rangeRestrict y
    exact LinearMap.congr_fun (hg'.trans hg.symm) x
  · rintro ⟨g, hg, -⟩ _ ⟨x, hx, rfl⟩
    rw [← ker_rangeRestrict] at hx
    change (T.comp (f.comp e)) x = 0
    rw [← hg, comp_apply, mem_ker.mp hx, map_zero]

/-- Any comparison square must kill the ambiguity, even if its target
operator is only specified on the image. -/
theorem le_ker_of_square (T : W →ₗ[R] N) (p : Module.End R (range (T.comp f)))
    (hp : p.comp (T.comp f).rangeRestrict = (T.comp f).rangeRestrict.comp e) :
    ambiguity f e ≤ ker T := by
  rintro _ ⟨x, hx, rfl⟩
  have hz : (T.comp f).rangeRestrict x = 0 := by
    apply Subtype.ext
    change T (f x) = 0
    rw [mem_ker.mp hx, map_zero]
  have he := LinearMap.congr_fun hp x
  rw [comp_apply, hz, map_zero] at he
  exact congrArg Subtype.val he.symm

/-- Forget and take the quotient by the ambiguity. Restricting to the
image avoids choosing a complement to the part seen by f. -/
abbrev reduced := (ambiguity f e).mkQ.comp f

theorem reduced_square (he : IsIdempotentElem e) :
    ∃! p : Module.End R (range (reduced f e)), IsIdempotentElem p ∧
      p.comp (reduced f e).rangeRestrict = (reduced f e).rangeRestrict.comp e := by
  let r := (reduced f e).rangeRestrict
  have hk (x : V) : r x = 0 ↔ f x ∈ ambiguity f e := by
    rw [← mem_ker, ker_rangeRestrict]
    exact Submodule.Quotient.mk_eq_zero _
  have hker : ker r ≤ ker (r.comp e) := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := (hk x).mp (mem_ker.mp hx)
    change f (e z) = f x at hzx
    apply (hk (e x)).mpr
    refine ⟨x - e z + z, mem_ker.mpr (by rw [map_add, map_sub, hzx, sub_self, mem_ker.mp hz, zero_add]), ?_⟩
    have hez : e (e z) = e z := LinearMap.congr_fun he.eq z
    rw [comp_apply, map_add, map_sub, hez, sub_add_cancel]
  have hs : Function.Surjective r := (reduced f e).surjective_rangeRestrict
  let p := liftOfSurjective hs ⟨_, hker⟩
  have hp (x : V) : p (r x) = r (e x) := equivOfSurjective_apply hs hker
  refine ⟨p, ⟨?_, LinearMap.ext hp⟩, fun p' hp' ↦ LinearMap.ext fun y ↦ ?_⟩
  · apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := hs y
    change p (p (r x)) = p (r x)
    rw [hp, hp, show e (e x) = e x from LinearMap.congr_fun he.eq x]
  · obtain ⟨x, rfl⟩ := hs y
    exact (LinearMap.congr_fun hp'.2 x).trans (hp x).symm

end HodgeConjecture.ProjectorDescent
