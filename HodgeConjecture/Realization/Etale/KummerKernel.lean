module

public import HodgeConjecture.Realization.Etale.KummerUnits
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-!
# The roots-of-unity kernel

The first two terms of the Kummer sequence are exact even on presheaves.
Only the last epimorphism needs a topology in which roots exist locally.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleTate

open AlgebraicGeometry CategoryTheory Opposite EtaleCohomology

open Limits

/-- Inclusion of the m-th roots of unity in the unit group. -/
def rootsInclusion (m : ℕ) : rootsPresheaf m ⟶ unitsPresheaf where
  app U := AddCommGrpCat.ofHom
    { toFun := fun x ↦ ULift.up (Additive.ofMul x.down.toMul.val)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  naturality _ _ _ := by rfl

instance rootsInclusion_mono (m : ℕ) : Mono (rootsInclusion m) := by
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro U
  rw [AddCommGrpCat.mono_iff_injective]
  intro a b h
  apply ULift.ext
  apply Additive.toMul.injective
  apply Subtype.ext
  exact congrArg (fun z : ULift.{1} (Additive (Scheme.Γ.obj U)ˣ) ↦ z.down.toMul) h

/-- Multiplication by m in additive notation is the m-th power on units. -/
theorem unitsPower_apply (m : ℕ) (U : Scheme.{0}ᵒᵖ) (x : ULift.{1} (Additive (Scheme.Γ.obj U)ˣ)) :
    (show (Scheme.Γ.obj U)ˣ from ((m • 𝟙 unitsPresheaf).app U x).down.toMul) = x.down.toMul ^ m := by
  change (m • x.down).toMul = _
  rw [toMul_nsmul]

def kummerPresheaf (m : ℕ) : ShortComplex (Scheme.{0}ᵒᵖ ⥤ Ab.{1}) :=
  ShortComplex.mk (rootsInclusion m) (m • 𝟙 unitsPresheaf) (by
    rw [Preadditive.comp_nsmul, Category.comp_id, ← Category.id_comp (rootsInclusion m),
      ← Preadditive.nsmul_comp, rootsPresheaf_killed, zero_comp])

theorem kummerPresheaf_exact (m : ℕ) : (kummerPresheaf m).Exact := by
  apply ShortComplex.exact_of_f_is_kernel
  apply evaluationJointlyReflectsLimits
  intro U
  let E := (evaluation Scheme.{0}ᵒᵖ Ab.{1}).obj U
  apply (KernelFork.isLimitMapConeEquiv _ E).2
  have : Mono (((kummerPresheaf m).map E).f) :=
    (NatTrans.mono_iff_mono_app (rootsInclusion m)).mp inferInstance U
  suffices h : ((kummerPresheaf m).map E).Exact from h.fIsKernel
  rw [ShortComplex.ab_exact_iff]
  intro x hx
  change ULift.{1} (Additive (Scheme.Γ.obj U)ˣ) at x
  have h : x.down.toMul ^ m = 1 := by
    rw [← unitsPower_apply m U x]
    exact congrArg (fun z : ULift.{1} (Additive (Scheme.Γ.obj U)ˣ) ↦ z.down.toMul) hx
  exact ⟨ULift.up (Additive.ofMul (⟨x.down.toMul, h⟩ :
    rootsOfUnity m (Scheme.Γ.obj U))), rfl⟩

/-- Raising roots to the ℓ-th power agrees with multiplication by ℓ on units. -/
theorem rootsInclusion_power (ℓ n : ℕ) :
    Functor.whiskerLeft Scheme.Γ
      (Functor.whiskerRight (rootsTransition ℓ n) AddCommGrpCat.uliftFunctor.{1}) ≫
        rootsInclusion (ℓ ^ n) =
      rootsInclusion (ℓ ^ (n + 1)) ≫ (ℓ • 𝟙 unitsPresheaf) := by
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  apply ULift.ext
  apply Additive.toMul.injective
  exact (unitsPower_apply ℓ U ((rootsInclusion (ℓ ^ (n + 1))).app U x)).symm

end HodgeConjecture.EtaleTate
