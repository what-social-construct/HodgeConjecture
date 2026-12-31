module

public import HodgeConjecture.Realization.Etale.LocalRoot
public import HodgeConjecture.Realization.Etale.TateTower

/-!
# Roots of unity are locally constant

On a scheme over an algebraically closed field of characteristic zero,
each section of the presheaf of roots of unity agrees near a given point
with a root pulled back from the base. On any nonempty scheme over a
field the base root is uniquely determined by its pullback.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleCohomology

open AlgebraicGeometry CategoryTheory Opposite EtaleTate

private theorem germ_restrict {U : Scheme.{0}} (u : U) {s t : Γ(U, ⊤)}
    (h : U.presheaf.germ ⊤ u trivial s = U.presheaf.germ ⊤ u trivial t) :
    ∃ (V : U.Opens) (_ : u ∈ V), V.ι.appTop s = V.ι.appTop t := by
  have hu' : u ∈ (⊤ : U.Opens) := trivial
  obtain ⟨V, hu, i, j, hij⟩ := U.presheaf.germ_eq u hu' hu' s t h
  refine ⟨V, hu, ?_⟩
  have hV := congrArg (U.presheaf.map (homOfLE (Scheme.Opens.ι_image_le V ⊤)).op) hij
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp] at hV
  exact hV

/-- A root near a point is pulled back from the algebraically closed field. -/
theorem root_neighborhood {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {U : Scheme.{0}} (a : U ⟶ Spec (.of k)) {m : ℕ} (hm : 0 < m)
    (x : (rootsPresheaf m).obj (op U)) (u : U) :
    ∃ (V : U.Opens) (_ : u ∈ V) (c : (rootsPresheaf m).obj (op (Spec (.of k)))),
      (rootsPresheaf m).map (V.ι ≫ a).op c = (rootsPresheaf m).map V.ι.op x := by
  change ULift.{1} (Additive (rootsOfUnity m Γ(U, ⊤))) at x
  let r : Γ(U, ⊤) := x.down.toMul.val.val
  have hr : r ^ m = 1 := (mem_rootsOfUnity' _ _).mp x.down.toMul.property
  let g := (U.presheaf.germ ⊤ u trivial).hom
  let b := (Scheme.ΓSpecIso (.of k)).inv.hom
  let j : k →+* U.presheaf.stalk u := g.comp (a.appTop.hom.comp b)
  have hg : g r ^ m = 1 := by rw [← map_pow, hr, map_one]
  obtain ⟨c, hc⟩ := root_local j hm (g r) hg
  have hp : c ^ m = 1 := j.injective (by rw [map_pow, hc, hg, map_one])
  have hb : b c ^ m = 1 := by rw [← map_pow, hp, map_one]
  obtain ⟨V, hu, hV⟩ := germ_restrict u (s := a.appTop (b c)) (t := r) hc
  let : NeZero m := ⟨hm.ne'⟩
  refine ⟨V, hu, ULift.up (Additive.ofMul (rootsOfUnity.mkOfPowEq _ hb)), ?_⟩
  apply ULift.ext
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  change (V.ι ≫ a).appTop (b c) = V.ι.appTop r
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hV]

/-- Pullback of roots from a field is injective on any nonempty scheme over it. -/
theorem root_injective {k : Type} [Field k] {U : Scheme.{0}} (a : U ⟶ Spec (.of k))
    (m : ℕ) [Nonempty U] : Function.Injective ((rootsPresheaf m).map a.op) := by
  let u : U := Classical.arbitrary U
  let g := (U.presheaf.germ ⊤ u trivial).hom
  let e := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  let j : k →+* U.presheaf.stalk u := g.comp (a.appTop.hom.comp e.symm.toRingHom)
  intro x y h
  change ULift.{1} (Additive (rootsOfUnity m Γ(Spec (.of k), ⊤))) at x y
  have hh := congrArg (fun z : ULift.{1} (Additive (rootsOfUnity m Γ(U, ⊤))) ↦
    z.down.toMul.val.val) h
  apply ULift.ext
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  apply e.injective
  apply j.injective
  change g (a.appTop (e.symm (e _))) = g (a.appTop (e.symm (e _)))
  rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
  exact congrArg g hh

end HodgeConjecture.EtaleCohomology
