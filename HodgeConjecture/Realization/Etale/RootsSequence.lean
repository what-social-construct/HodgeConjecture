module

public import HodgeConjecture.Realization.Etale.KummerClass

/-!
# Adjacent finite Tate coefficients

On the small étale site of a complex scheme the ℓ-th power map from
μ_{ℓ^(n+1)} to μ_{ℓ^n} has kernel μ_ℓ. The kernel calculation holds
on presheaves. For surjectivity we use the étale root cover of a unit.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleTate

open AlgebraicGeometry CategoryTheory Opposite EtaleCohomology Limits

variable (ℓ n : ℕ)

/-- An ℓ-th root of unity belongs to every positive level of the tower. -/
def rootsLevelInclusion : rootsPresheaf (ℓ ^ 1) ⟶ rootsPresheaf (ℓ ^ (n + 1)) where
  app U := AddCommGrpCat.ofHom
    { toFun := fun x ↦ ULift.up (Additive.ofMul (⟨x.down.toMul.val,
        rootsOfUnity_le_of_dvd (pow_dvd_pow ℓ (Nat.succ_le_succ (Nat.zero_le n)))
          x.down.toMul.property⟩ :
          rootsOfUnity (ℓ ^ (n + 1)) (Scheme.Γ.obj U)))
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  naturality _ _ _ := by rfl

instance rootsLevelInclusion_mono : Mono (rootsLevelInclusion ℓ n) := by
  have h : rootsLevelInclusion ℓ n ≫ rootsInclusion (ℓ ^ (n + 1)) =
      rootsInclusion (ℓ ^ 1) := by
    apply NatTrans.ext
    funext U
    rfl
  exact mono_of_mono_fac h

/-- The sequence of presheaves before passage to the small étale site. -/
def rootsPresheafSequence : ShortComplex (Scheme.{0}ᵒᵖ ⥤ Ab.{1}) :=
  ShortComplex.mk (rootsLevelInclusion ℓ n)
    (Functor.whiskerLeft Scheme.Γ
      (Functor.whiskerRight (rootsTransition ℓ n) AddCommGrpCat.uliftFunctor.{1})) (by
        apply NatTrans.ext
        funext U
        apply ConcreteCategory.hom_ext
        intro x
        apply ULift.ext
        apply Additive.toMul.injective
        apply Subtype.ext
        exact (congrArg (fun k : ℕ ↦ x.down.toMul.val ^ k) (pow_one ℓ).symm).trans
          x.down.toMul.property)

theorem rootsPresheafSequence_exact : (rootsPresheafSequence ℓ n).Exact := by
  apply ShortComplex.exact_of_f_is_kernel
  apply evaluationJointlyReflectsLimits
  intro U
  let E := (evaluation Scheme.{0}ᵒᵖ Ab.{1}).obj U
  apply (KernelFork.isLimitMapConeEquiv _ E).2
  have : Mono (((rootsPresheafSequence ℓ n).map E).f) :=
    (NatTrans.mono_iff_mono_app (rootsLevelInclusion ℓ n)).mp inferInstance U
  suffices h : ((rootsPresheafSequence ℓ n).map E).Exact from h.fIsKernel
  rw [ShortComplex.ab_exact_iff]
  intro x hx
  change ULift.{1} (Additive (rootsOfUnity (ℓ ^ (n + 1)) (Scheme.Γ.obj U))) at x
  have h : x.down.toMul.val ^ ℓ = 1 := by
    exact congrArg (fun z : ULift.{1} (Additive (rootsOfUnity (ℓ ^ n) (Scheme.Γ.obj U))) ↦
      z.down.toMul.val) hx
  exact ⟨ULift.up (Additive.ofMul (⟨x.down.toMul.val, by rw [mem_rootsOfUnity, pow_one, h]⟩ :
    rootsOfUnity (ℓ ^ 1) (Scheme.Γ.obj U))), rfl⟩

variable {X : Scheme.{0}}

/-- The ℓ-th power map on adjacent root sheaves is locally surjective. -/
theorem smallTransition_epi (p : X ⟶ Spec (.of ℂ)) (hℓ : 0 < ℓ) :
    Epi (smallTransition ℓ n X) := by
  let R := (Functor.whiskeringLeft _ _ Ab.{1}).obj (Scheme.Etale.forget X ⋙ Over.forget X).op
  let t := Functor.whiskerLeft Scheme.Γ
    (Functor.whiskerRight (rootsTransition ℓ n) AddCommGrpCat.uliftFunctor.{1})
  change Epi ((presheafToSheaf X.smallEtaleTopology Ab.{1}).map (R.map t))
  rw [← Sheaf.isLocallySurjective_iff_epi', Presheaf.isLocallySurjective_presheafToSheaf_map_iff]
  constructor
  intro U x
  change ULift.{1} (Additive (rootsOfUnity (ℓ ^ n) Γ(U.left, ⊤))) at x
  apply root_sieve_mem p ℓ hℓ U x.down.toMul.val
  intro V f v hv
  have hv' : v ∈ rootsOfUnity (ℓ ^ (n + 1)) Γ(V.left, ⊤) := by
    rw [mem_rootsOfUnity, pow_succ', pow_mul, hv, ← map_pow,
      (mem_rootsOfUnity _ _).mp x.down.toMul.property, map_one]
  refine ⟨ULift.up (Additive.ofMul (⟨v, hv'⟩ :
    rootsOfUnity (ℓ ^ (n + 1)) Γ(V.left, ⊤))), ?_⟩
  apply ULift.ext
  apply Additive.toMul.injective
  exact Subtype.ext hv

/-- The adjacent coefficient sequence μ_ℓ → μ_{ℓ^(n+1)} → μ_{ℓ^n}. -/
def rootsSequence (X : Scheme.{0}) (ℓ n : ℕ) : ShortComplex (smallSheaf X) :=
  (rootsPresheafSequence ℓ n).map (smallSheafify X)

theorem rootsSequence_exact (p : X ⟶ Spec (.of ℂ)) (ℓ n : ℕ) [Fact ℓ.Prime] :
    (rootsSequence X ℓ n).ShortExact := by
  have : PreservesFiniteLimits (smallSheafify X) := by
    unfold smallSheafify
    infer_instance
  have : PreservesFiniteColimits (smallSheafify X) := by
    unfold smallSheafify
    infer_instance
  exact ShortComplex.ShortExact.mk' ((rootsPresheafSequence_exact ℓ n).map (smallSheafify X))
    ((smallSheafify X).map_mono (rootsLevelInclusion ℓ n))
    (smallTransition_epi ℓ n p (Fact.out : ℓ.Prime).pos)

end HodgeConjecture.EtaleTate
