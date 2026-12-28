module

public import HodgeConjecture.Cycles.IsomorphismTransport
public import HodgeConjecture.Cycles.RationalChowPushforward
public import HodgeConjecture.Realization.CycleResidues

/-!
# Scheme involutions on cycles, Chow and Betti cohomology

Use the actual pushforward on homogeneous rational cycles and the pullback
on singular cohomology. For an involution both directions use the same
scheme morphism. Use any grading preserved on integral supports.
Compatibility of a realization reduces to its values on
the individual integral supports of the prescribed degree.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.InvolutionCycleClass

open AlgebraicGeometry CategoryTheory SchemeCycles OpenCycleClass AmbientCycleClass

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) (e : X ≅ X) (ho : e.hom ≫ f = f)
    (δ : DimensionFunction X)
    (hd : ∀ W, supportDegree δ (closedImageSubscheme e.hom W) = supportDegree δ W)
    (n : ℤ) (m : ℕ)

def cyclePush : Module.End ℚ (cyclesOfDegree ℚ δ n) :=
  gradedClosedImmersionPushforwardWithCoefficients ℚ δ δ e.hom hd n

theorem cyclePush_involutive (he : e.hom ≫ e.hom = 𝟙 X) :
    Function.Involutive (cyclePush e δ hd n) := by
  intro c
  apply Subtype.ext
  change ((closedImmersionPushforward ℚ e.hom).comp
    (closedImmersionPushforward ℚ e.hom)) c.val = c.val
  rw [closedImmersionPushforward_comp]
  simp only [he, closedImmersionPushforward_id, LinearMap.id_apply]

def betti : Module.End ℚ (SchemeBetti.Cohomology f m) :=
  (SchemeBetti.pullback e.hom ho m).hom

theorem betti_involutive (he : e.hom ≫ e.hom = 𝟙 X) :
    Function.Involutive (betti f e ho m) := by
  intro z
  change (SchemeBetti.pullback e.hom ho m ≫ SchemeBetti.pullback e.hom ho m) z = z
  rw [← SchemeBetti.pullback_comp]
  simp only [he, SchemeBetti.pullback_id]
  rfl

variable [IsNoetherian X]

def chowPush : Module.End ℚ (RationalChowGroup δ n) :=
  rationalChowClosedImmersionPushforward δ δ e.hom hd n

theorem class_cyclePush (c : cyclesOfDegree ℚ δ n) :
    rationalClassMap δ n (cyclePush e δ hd n c) =
      chowPush e δ hd n (rationalClassMap δ n c) := rfl

theorem chowPush_involutive (he : e.hom ≫ e.hom = 𝟙 X) :
    Function.Involutive (chowPush e δ hd n) := by
  intro z
  obtain ⟨c,rfl⟩ := rationalClassMap_surjective δ n z
  rw [← class_cyclePush, ← class_cyclePush, cyclePush_involutive e δ hd n he c]

theorem chowPush_fundamentalClass (W : IntegralClosedSubscheme X) (hW : supportDegree δ W = n) :
    chowPush e δ hd n (fundamentalClass δ n W hW) =
      fundamentalClass δ n (closedImageSubscheme e.hom W) ((hd W).trans hW) := by
  apply congrArg (rationalClassMap δ n)
  exact Subtype.ext (closedImmersionPushforward_fundamentalCycle e.hom ℚ W)

/-- Only the fundamental classes of integral degree-n supports enter the test. -/
theorem commutes_iff (cl : RationalChowGroup δ n →ₗ[ℚ] SchemeBetti.Cohomology f m) :
    (∀ z, cl (chowPush e δ hd n z) = betti f e ho m (cl z)) ↔
      ∀ W hW, cl (fundamentalClass δ n (closedImageSubscheme e.hom W)
        ((hd W).trans hW)) = betti f e ho m (cl (fundamentalClass δ n W hW)) := by
  constructor
  · intro h W hW
    rw [← chowPush_fundamentalClass e δ hd, h]
  · intro h z
    have he : cl.comp (chowPush e δ hd n) = (betti f e ho m).comp cl := by
      apply OpenCycleClass.ext δ n
      intro W hW
      rw [LinearMap.comp_apply, chowPush_fundamentalClass, LinearMap.comp_apply, h]
    exact LinearMap.congr_fun he z

theorem ofGenerators_commutes_iff
    (a : ∀ W : IntegralClosedSubscheme X, supportDegree δ W = n → SchemeBetti.Cohomology f m)
    (ha : KillsPrincipal f δ n m a) :
    (∀ z, ofGenerators f δ n m a ha (chowPush e δ hd n z) =
      betti f e ho m (ofGenerators f δ n m a ha z)) ↔
      ∀ W hW, a (closedImageSubscheme e.hom W) ((hd W).trans hW) =
        betti f e ho m (a W hW) := by
  rw [commutes_iff]
  simp only [ofGenerators_fundamentalClass]

open SingularSupports

omit [AlgebraicGeometry.IsNoetherian X] in
/-- For an involution, image of the algebraic support is inverse image
on complex points. -/
theorem preimage_support (he : e.hom ≫ e.hom = 𝟙 X) (W : IntegralClosedSubscheme X) :
    (SchemeBetti.map e.hom ho) ⁻¹' complexSupport f W =
      complexSupport f (closedImageSubscheme e.hom W) := by
  have hi : e.inv = e.hom := (cancel_epi e.hom).mp (e.hom_inv_id.trans he.symm)
  have h := ideal_comap_iso_eq_map_inv e W.val
  rw [hi] at h
  ext x
  change (∃ t, e.hom.base (x.hom.base t) ∈ W.val.support) ↔
    ∃ t, x.hom.base t ∈ (W.val.map e.hom).support
  rw [← h, Scheme.IdealSheafData.support_comap]
  rfl

/-- Positive-degree compatibility requires equality of the two relative
orientations only modulo the boundary from the complement. -/
theorem ofResidues_commutes_iff (he : e.hom ≫ e.hom = 𝟙 X) (k : ℕ)
    (τ : Representatives f δ n (k + 1)) (hτ : HasResidues f δ n k τ) :
    (∀ z, ofResidues f δ n k τ hτ (chowPush e δ hd n z) =
      betti f e ho (k + 1) (ofResidues f δ n k τ hτ z)) ↔
      ∀ W hW, ∃ b, residue _ (complexSupport f (closedImageSubscheme e.hom W)) k b =
        τ (closedImageSubscheme e.hom W) ((hd W).trans hW) -
          SingularSupportsPullback.pullback (SchemeBetti.map e.hom ho)
            (preimage_support f e ho he W).subset (k + 1) (τ W hW) := by
  rw [commutes_iff]
  refine forall_congr' fun W ↦ forall_congr' fun hW ↦ ?_
  rw [ofResidues_fundamentalClass, ofResidues_fundamentalClass,
    exists_residue_iff, map_sub, sub_eq_zero]
  have h := LinearMap.congr_fun (SingularSupportsPullback.pullback_forget
    (SchemeBetti.map e.hom ho) (preimage_support f e ho he W).subset (k + 1)) (τ W hW)
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  rw [h]
  rfl

end HodgeConjecture.InvolutionCycleClass
