module

public import HodgeConjecture.Realization.Etale.KummerKernel
public import HodgeConjecture.Realization.Etale.UnitsSheaf
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Sections of finite Tate coefficients on an integral complex scheme

A global root of unity is integral over ℂ. Since the ring of global
sections is a domain, the root belongs to ℂ. Restriction along any
chosen complex point therefore inverts pullback on these sections.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleTate

open AlgebraicGeometry CategoryTheory Opposite

private theorem root_constant {R : Type} [CommRing R] [IsDomain R] (j : ℂ →+* R)
    {m : ℕ} (hm : 0 < m) (x : R) (hx : x ^ m = 1) : ∃ c, j c = x := by
  let : Algebra ℂ R := j.toAlgebra
  have hx' : _root_.IsIntegral ℂ x := _root_.IsIntegral.of_pow hm (by rw [hx]; exact isIntegral_one)
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := ℂ) (K := integralClosure ℂ R)).2 (⟨x, hx'⟩ : integralClosure ℂ R)
  exact ⟨c, congrArg Subtype.val hc⟩

variable (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)

private def muInUnits : (mu ℓ n).obj ⟶ unitsPresheaf :=
  (sheafToPresheaf _ _).map ((presheafToSheaf _ _).map (rootsInclusion (ℓ ^ n)) ≫ bigUnitsIso.hom)

private theorem muInUnits_mono : Mono (muInUnits ℓ n) := by
  unfold muInUnits
  infer_instance

private def rootValue {X : Scheme.{0}} (x : (mu ℓ n).obj.obj (op X)) : Γ(X, ⊤) :=
  ((muInUnits ℓ n).app (op X) x).down.toMul.val

private theorem rootValue_pow {X : Scheme.{0}} (x : (mu ℓ n).obj.obj (op X)) :
    rootValue ℓ n x ^ (ℓ ^ n) = 1 := by
  have hx : (ℓ ^ n : ℕ) • x = 0 :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
      (congrArg (fun f : mu ℓ n ⟶ mu ℓ n ↦ f.hom.app (op X)) (mu_killed ℓ n))) x
  let u : ULift.{1} (Additive Γ(X, ⊤)ˣ) := (muInUnits ℓ n).app (op X) x
  have hu : (ℓ ^ n : ℕ) • u = 0 := by
    change (ℓ ^ n : ℕ) • (muInUnits ℓ n).app (op X) x = 0
    rw [← map_nsmul, hx, map_zero]
  have h : (ℓ ^ n : ℕ) • u.down = 0 := congrArg ULift.down hu
  have hp : u.down.toMul ^ (ℓ ^ n) = 1 := by
    rw [← toMul_nsmul, h, toMul_zero]
  change u.down.toMul.val ^ (ℓ ^ n) = 1
  rw [← Units.val_pow_eq_pow_val, hp, Units.val_one]

private theorem rootValue_map {X Y : Scheme.{0}} (f : X ⟶ Y)
    (x : (mu ℓ n).obj.obj (op Y)) :
    rootValue ℓ n ((mu ℓ n).obj.map f.op x) = Scheme.Γ.map f.op (rootValue ℓ n x) := by
  unfold rootValue
  erw [← AddCommGrpCat.comp_apply, (muInUnits ℓ n).naturality, AddCommGrpCat.comp_apply]
  rfl

/-- Every finite Tate section is the pullback of its value at the chosen complex point. -/
theorem mu_sections_surjective {X : Scheme.{0}} [IsIntegral X]
    (p : X ⟶ Spec (.of ℂ)) (s : Spec (.of ℂ) ⟶ X) (hs : s ≫ p = 𝟙 _) (ℓ : ℕ)
    [Fact ℓ.Prime] (n : ℕ) : Function.Surjective ((mu ℓ n).obj.map p.op) := by
  intro x
  refine ⟨(mu ℓ n).obj.map s.op x, ?_⟩
  have hmono := (NatTrans.mono_iff_mono_app _).mp (muInUnits_mono ℓ n) (op X)
  apply (AddCommGrpCat.mono_iff_injective _).mp hmono
  apply ULift.ext
  apply Additive.toMul.injective
  apply Units.ext
  change rootValue ℓ n _ = rootValue ℓ n x
  rw [rootValue_map, rootValue_map]
  let j := (Scheme.Γ.map p.op).hom.comp (Scheme.ΓSpecIso (.of ℂ)).inv.hom
  have : IsDomain (Scheme.Γ.obj (op X)) := inferInstanceAs (IsDomain Γ(X, ⊤))
  obtain ⟨c, hc⟩ := root_constant j (pow_pos (Fact.out : ℓ.Prime).pos n) _ (rootValue_pow ℓ n x)
  erw [← hc]
  let a := (Scheme.ΓSpecIso (.of ℂ)).inv c
  change Scheme.Γ.map p.op (Scheme.Γ.map s.op (Scheme.Γ.map p.op a)) = Scheme.Γ.map p.op a
  have h : Scheme.Γ.map p.op ≫ Scheme.Γ.map s.op = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp, hs, op_id, Scheme.Γ.map_id]
  exact congrArg (Scheme.Γ.map p.op) (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) a)

end HodgeConjecture.EtaleTate
