module

public import HodgeConjecture.Realization.Etale.KummerKernel
public import HodgeConjecture.Realization.Etale.KummerCover
public import Mathlib.CategoryTheory.Sites.EpiMono

/-!
# The small étale Kummer sequence on a complex scheme

In the source of the power map use multiplication by ℓ as transition.
In its target use the identity. The kernel transition is the original
ℓ-th power map on roots of unity.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleTate

open AlgebraicGeometry CategoryTheory Opposite EtaleCohomology

variable {X : Scheme.{0}}

/-- Étale local lifting of units makes the sheafified power map epic. -/
theorem unitsPower_epi (p : X ⟶ Spec (.of ℂ)) (m : ℕ) (hm : 0 < m) :
    Epi ((smallSheafify X).map (m • 𝟙 unitsPresheaf)) := by
  let R := (Functor.whiskeringLeft _ _ Ab.{1}).obj (Scheme.Etale.forget X ⋙ Over.forget X).op
  change Epi ((presheafToSheaf X.smallEtaleTopology Ab.{1}).map (R.map (m • 𝟙 unitsPresheaf)))
  rw [← Sheaf.isLocallySurjective_iff_epi', Presheaf.isLocallySurjective_presheafToSheaf_map_iff]
  constructor
  intro U x
  change ULift.{1} (Additive Γ(U.left, ⊤)ˣ) at x
  apply root_sieve_mem p m hm U x.down.toMul
  intro V f v hv
  refine ⟨ULift.up (Additive.ofMul v), ?_⟩
  apply ULift.ext
  apply Additive.toMul.injective
  exact (unitsPower_apply m (op V.left) (ULift.up (Additive.ofMul v))).trans hv

instance smallSheafify_additive (X : Scheme.{0}) : (smallSheafify X).Additive := by
  unfold smallSheafify
  infer_instance

def kummerSequence (X : Scheme.{0}) (m : ℕ) : ShortComplex (smallSheaf X) :=
  (kummerPresheaf m).map (smallSheafify X)

theorem kummerSequence_exact (p : X ⟶ Spec (.of ℂ)) (m : ℕ) (hm : 0 < m) :
    (kummerSequence X m).ShortExact := by
  have : Limits.PreservesFiniteLimits (smallSheafify X) := by
    unfold smallSheafify
    infer_instance
  have : Limits.PreservesFiniteColimits (smallSheafify X) := by
    unfold smallSheafify
    infer_instance
  exact ShortComplex.ShortExact.mk' ((kummerPresheaf_exact m).map (smallSheafify X))
    ((smallSheafify X).map_mono (rootsInclusion m)) (unitsPower_epi p m hm)

theorem kummerSequence_g (X : Scheme.{0}) (m : ℕ) :
    (kummerSequence X m).g = m • 𝟙 (smallUnits X) := by
  change (smallSheafify X).map (m • 𝟙 unitsPresheaf) = _
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  rfl

/-- The morphism (power, power, identity) between adjacent Kummer sequences. -/
def kummerStep (X : Scheme.{0}) (ℓ n : ℕ) : kummerSequence X (ℓ ^ (n + 1)) ⟶
    kummerSequence X (ℓ ^ n) :=
  ShortComplex.homMk (smallTransition ℓ n X)
    ((smallSheafify X).map (ℓ • 𝟙 unitsPresheaf)) (𝟙 (smallUnits X)) (by
      let t := Functor.whiskerLeft Scheme.Γ
        (Functor.whiskerRight (rootsTransition ℓ n) AddCommGrpCat.uliftFunctor.{1})
      change (smallSheafify X).map t ≫ (smallSheafify X).map (rootsInclusion (ℓ ^ n)) =
        (smallSheafify X).map (rootsInclusion (ℓ ^ (n + 1))) ≫ _
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact (smallSheafify X).congr_map (rootsInclusion_power ℓ n)) (by
      change (smallSheafify X).map (ℓ • 𝟙 unitsPresheaf) ≫
          (smallSheafify X).map ((ℓ ^ n) • 𝟙 unitsPresheaf) =
        (smallSheafify X).map ((ℓ ^ (n + 1)) • 𝟙 unitsPresheaf) ≫ 𝟙 _
      rw [Category.comp_id, ← Functor.map_comp, Preadditive.comp_nsmul,
        Category.comp_id, smul_smul, pow_succ])

end HodgeConjecture.EtaleTate
