module

public import HodgeConjecture.Realization.Etale.PointVanishing
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# First cohomology via descent of local lifts

For a short exact sequence of big étale sheaves, the difference of two
restrictions of a local lift is a cocycle in the kernel. A coboundary
adjusts the lift so it descends. Applying this to an injective presentation
gives a criterion for vanishing of first cohomology over a scheme.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleCohomology

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite

variable (F : SiteSheaf) {X Y : Scheme.{0}} (p : Y ⟶ X)

/-- Test the cocycle equation on arbitrary triples over X. -/
def IsCechOneCocycle (c : F.obj.obj (op (pullback p p))) : Prop :=
  ∀ (T : Scheme.{0}) (u v w : T ⟶ Y) (huv : u ≫ p = v ≫ p) (hvw : v ≫ p = w ≫ p),
    F.obj.map (pullback.lift u v huv).op c + F.obj.map (pullback.lift v w hvw).op c =
      F.obj.map (pullback.lift u w (huv.trans hvw)).op c

/-- Every cocycle is a difference of restrictions of a section. -/
def CechOneTrivial : Prop :=
  ∀ c, IsCechOneCocycle F p c → ∃ b : F.obj.obj (op Y),
    c = F.obj.map (pullback.snd p p).op b - F.obj.map (pullback.fst p p).op b

private theorem singleton_sheaf
    (hp : Sieve.generate (Presieve.singleton p) ∈ Scheme.etaleTopology X) :
    Presieve.IsSheafFor (F.obj ⋙ forget Ab.{1}) (Presieve.singleton p) := by
  have h := (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget Ab.{1})).mp F.property
  exact ((isSheaf_iff_isSheaf_of_type _ _).mp h).isSheafFor _ hp

private theorem pull_diff (b : F.obj.obj (op Y)) {T : Scheme.{0}} (u v : T ⟶ Y)
    (h : u ≫ p = v ≫ p) :
    F.obj.map (pullback.lift u v h).op
      (F.obj.map (pullback.snd p p).op b - F.obj.map (pullback.fst p p).op b) =
    F.obj.map v.op b - F.obj.map u.op b := by
  rw [map_sub, ← AddCommGrpCat.comp_apply, ← AddCommGrpCat.comp_apply,
    ← F.obj.map_comp, ← F.obj.map_comp, ← op_comp, ← op_comp,
    pullback.lift_snd, pullback.lift_fst]

private theorem cocycle_of_difference {G : SiteSheaf} (i : F ⟶ G) [Mono i]
    {c : F.obj.obj (op (pullback p p))} {b : G.obj.obj (op Y)}
    (h : i.hom.app _ c = G.obj.map (pullback.snd p p).op b -
      G.obj.map (pullback.fst p p).op b) :
    IsCechOneCocycle F p c := by
  intro T u v w huv hvw
  let ev := sheafToPresheaf Scheme.etaleTopology Ab.{1} ⋙
    (evaluation _ _).obj (op T)
  apply (AddCommGrpCat.mono_iff_injective _).mp (ev.map_mono i)
  change i.hom.app (op T) (_ + _) = i.hom.app (op T) _
  rw [map_add, NatTrans.naturality_apply, NatTrans.naturality_apply,
    NatTrans.naturality_apply, h, pull_diff, pull_diff, pull_diff]
  abel

variable {S : ShortComplex SiteSheaf}

/-- Descend a section of the quotient when the difference of local lifts is a coboundary. -/
theorem lift_of_cech_one (hS : S.ShortExact)
    (hp : Sieve.generate (Presieve.singleton p) ∈ Scheme.etaleTopology X)
    (hc : CechOneTrivial S.X₁ p) (x : S.X₃.obj.obj (op X))
    (y : S.X₂.obj.obj (op Y)) (hy : S.g.hom.app (op Y) y = S.X₃.obj.map p.op x) :
    ∃ z : S.X₂.obj.obj (op X), S.g.hom.app (op X) z = x := by
  let ev := sheafToPresheaf Scheme.etaleTopology Ab.{1} ⋙
    (evaluation _ _).obj (op (pullback p p))
  have h := hS.exact.map_of_mono_of_preservesKernel ev hS.mono_f inferInstance
  let d := S.X₂.obj.map (pullback.snd p p).op y - S.X₂.obj.map (pullback.fst p p).op y
  have hd : S.g.hom.app _ d = 0 := by
    dsimp only [d]
    rw [map_sub, NatTrans.naturality_apply, NatTrans.naturality_apply, hy,
      ← AddCommGrpCat.comp_apply, ← AddCommGrpCat.comp_apply,
      ← S.X₃.obj.map_comp, ← S.X₃.obj.map_comp, ← op_comp, ← op_comp,
      pullback.condition, sub_self]
  obtain ⟨c, hc'⟩ := (ShortComplex.ab_exact_iff _).mp h d hd
  change S.f.hom.app _ c = d at hc'
  have := hS.mono_f
  obtain ⟨b, hb⟩ := hc c (cocycle_of_difference S.X₁ p S.f (b := y) hc')
  rw [hb, map_sub, NatTrans.naturality_apply, NatTrans.naturality_apply] at hc'
  let z := y - S.f.hom.app (op Y) b
  have hz {T : Scheme.{0}} (u v : T ⟶ Y) (huv : u ≫ p = v ≫ p) :
      S.X₂.obj.map u.op z = S.X₂.obj.map v.op z := by
    have he := congrArg (S.X₂.obj.map (pullback.lift u v huv).op) hc'
    dsimp only [d] at he
    rw [pull_diff, pull_diff] at he
    dsimp only [z]
    rw [map_sub, map_sub]
    exact (sub_eq_sub_iff_sub_eq_sub.mp he.symm).symm
  obtain ⟨a, ha, _⟩ := Presieve.isSheafFor_singleton.mp (singleton_sheaf S.X₂ p hp) z hz
  change S.X₂.obj.map p.op a = z at ha
  refine ⟨a, Presieve.isSeparatedFor_singleton.mp
    (singleton_sheaf S.X₃ p hp).isSeparatedFor ?_⟩
  change S.X₃.obj.map p.op (S.g.hom.app (op X) a) = S.X₃.obj.map p.op x
  rw [← NatTrans.naturality_apply, ha]
  have hzero : S.g.hom.app (op Y) (S.f.hom.app (op Y) b) = 0 := by
    let e := sheafToPresheaf Scheme.etaleTopology Ab.{1} ⋙
      (evaluation _ _).obj (op Y)
    exact ConcreteCategory.congr_hom
      (show e.map S.f ≫ e.map S.g = 0 by rw [← e.map_comp, S.zero, e.map_zero]) b
  dsimp only [z]
  rw [map_sub, hzero, sub_zero, hy]

attribute [local instance] grothendieck

/-- First cohomology vanishes if epi lifts are available on covers with trivial cocycles. -/
theorem first_subsingleton_of_lifts (X : Scheme.{0})
    (h : ∀ {G H : SiteSheaf} (g : G ⟶ H) [Epi g] (x : H.obj.obj (op X)),
      ∃ (Y : Scheme.{0}) (p : Y ⟶ X),
        Sieve.generate (Presieve.singleton p) ∈ Scheme.etaleTopology X ∧
        CechOneTrivial F p ∧ ∃ y : G.obj.obj (op Y), g.hom.app (op Y) y = H.obj.map p.op x) :
    Subsingleton (EtaleCohomology.H F 1 X) := by
  apply subsingleton_of_forall_eq 0
  intro a
  obtain ⟨ip⟩ := EnoughInjectives.presentation F
  let S := ip.shortComplex
  have hs : S.ShortExact := ip.shortExact_shortComplex
  obtain ⟨b, rfl⟩ := Ext.covariant_sequence_exact₁ (free.obj X) hs a
    (Ext.eq_zero_of_injective _) (rfl : 0 + 1 = 1)
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).surjective b
  have := hs.epi_g
  obtain ⟨Y, q, hq, hc, y, hy⟩ := h S.g (freeSections X _ f)
  obtain ⟨z, hz⟩ := lift_of_cech_one q hs hq hc _ y hy
  have he : (freeSections X _).symm z ≫ S.g = f := by
    apply (freeSections X _).injective
    rw [freeSections_comp, Equiv.apply_symm_apply, hz]
  rw [← he, ← Ext.mk₀_comp_mk₀_assoc, hs.comp_extClass, Ext.comp_zero]

end HodgeConjecture.EtaleCohomology
