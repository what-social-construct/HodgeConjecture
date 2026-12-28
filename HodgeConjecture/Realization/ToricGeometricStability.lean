module

public import HodgeConjecture.Realization.Chow.ToricSampleCycles
public import HodgeConjecture.Realization.CycleOperators
public import HodgeConjecture.Realization.ToricReadingHodge

/-!
# Testing geometric operators on the selected signed probes

A simultaneous action on cycles, Chow and cohomology can be compared
with the split flips and reversal just on the selected signed lines.
This gives both stabilities used by the toric tests. Under the coverage
hypotheses one raw representative of the corrected sample then suffices.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.InvolutionCycleClass

open AlgebraicGeometry CategoryTheory SchemeCycles

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) (e : X ≅ X) (ho : e.hom ≫ f = f)
    [LocallyOfFiniteType f]

local notation "δ" => DimensionFunction.ofLocallyOfFiniteType ℂ X f

include ho in
/-- The canonical grading over ℂ discharges the degree hypothesis of the
involution construction. An automorphism is also an open immersion. -/
theorem degree (W : IntegralClosedSubscheme X) :
    supportDegree δ (closedImageSubscheme e.hom W) = supportDegree δ W := by
  rw [supportDegree_closedImageSubscheme, supportDegree]
  simpa only [ho] using (DimensionFunction.ofLocallyOfFiniteType_apply_of_isOpenImmersion
    ℂ f e.hom (ambientGenericPoint W)).symm

end HodgeConjecture.InvolutionCycleClass

namespace HodgeConjecture.ToricTransport

open SplitChowCorrespondence SplitResidualProbes SplitChowTranspose CycleOperators

universe u

variable (K : Type u) [Field K] {I : Type u} [Fintype I] [DecidableEq I]
  (U : Submodule ℚ (EndAlgebra K I))
  {Z C H : Type*} [AddCommGroup Z] [Module ℚ Z] [AddCommGroup C] [Module ℚ C]
  [AddCommGroup H] [Module ℚ H] {q : Z →ₗ[ℚ] C} {cl : C →ₗ[ℚ] H}
  (L : EndAlgebra K I →ₗ[ℚ] H) (F : I → actions q cl) (T : actions q cl)

/-- The only required comparisons with L are on selected signed probes. -/
def OnProbes : Prop :=
  ∀ x ∈ generators K I, x ∈ U →
    (∀ t, (F t).val.2.2 (L x) = L (flipMap K t x)) ∧
    T.val.2.2 (L x) = L (reverseMap K x)

/-- For algebraicity alone one can compare after quotienting the Betti
space by the cycle image. The errors may be nonzero algebraic classes. -/
def OnProbesMod : Prop :=
  ∀ x ∈ generators K I, x ∈ U →
    (∀ t, (F t).val.2.2 (L x) - L (flipMap K t x) ∈ LinearMap.range cl) ∧
    T.val.2.2 (L x) - L (reverseMap K x) ∈ LinearMap.range cl

theorem mod_of_probes (h : OnProbes K U L F T) : OnProbesMod K U L F T := by
  intro x hx hu
  obtain ⟨hf,ht⟩ := h x hx hu
  exact ⟨fun t ↦ by rw [hf, sub_self]; exact Submodule.zero_mem _,
    by rw [ht, sub_self]; exact Submodule.zero_mem _⟩

variable (hu : U ≤ residual K I) (hs : Stable K U) (h : OnProbes K U L F T)

include hu hs

private theorem on_span (A B : EndAlgebra K I →ₗ[ℚ] H)
    (he : ∀ x ∈ generators K I, x ∈ U → A x = B x) :
    ∀ x ∈ U, A x = B x := by
  have hk : U ≤ LinearMap.ker (A - B) := by
    rw [stable_eq_span K hu hs.1 hs.2]
    apply Submodule.span_le.mpr
    rintro x ⟨hx,hx'⟩
    change A x - B x = 0
    exact sub_eq_zero.mpr (he x hx hx')
  intro x hx
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hk hx))

open SplitResidualObstruction

/-- The weaker comparison suffices even when the kernel of L fails
to be stable. The proof only uses the quotient on the Betti side. -/
theorem stable_of_probes_mod (hm : OnProbesMod K U L F T) :
    Stable K (U ⊓ Submodule.comap L (LinearMap.range cl)) := by
  let V := U ⊓ Submodule.comap L (LinearMap.range cl)
  have step (P : actions q cl) (g : Module.End ℚ (EndAlgebra K I))
      (hg : ∀ x ∈ U, g x ∈ U)
      (hp : ∀ x ∈ generators K I, x ∈ U → P.val.2.2 (L x) - L (g x) ∈ LinearMap.range cl) :
      ∀ x ∈ V, g x ∈ V := by
    let D := P.val.2.2.comp L - L.comp g
    have he : ∀ x ∈ U, obstruction K cl D x = 0 :=
      on_span K U hu hs (obstruction K cl D) 0
        (fun x hx hx' ↦ (obstruction_eq_zero_iff K cl D x).mpr (hp x hx hx'))
    intro x hx
    have hd : P.val.2.2 (L x) - L (g x) ∈ LinearMap.range cl :=
      (obstruction_eq_zero_iff K cl D x).mp (he x hx.1)
    have ha := (LinearMap.range cl).sub_mem (mem_range P (show L x ∈ LinearMap.range cl from hx.2)) hd
    rw [sub_sub_cancel] at ha
    exact ⟨hg x hx.1, ha⟩
  exact ⟨fun t ↦ step (F t) (flipMap K t) (hs.1 t) (fun x hx hx' ↦ (hm x hx hx').1 t),
    step T (reverseMap K) hs.2 (fun x hx hx' ↦ (hm x hx hx').2)⟩

include h

theorem chow_compatible_of_probes :
    Compatible K U cl L (fun t ↦ (F t).val.2.1) T.val.2.1 := by
  apply compatible_of_squares K U cl L (fun t ↦ (F t).val.2.2) T.val.2.2
    (fun t ↦ realize_apply (F t)) (realize_apply T)
  · intro t
    exact on_span K U hu hs ((F t).val.2.2.comp L) (L.comp (flipMap K t))
      (fun x hx hx' ↦ (h x hx hx').1 t)
  · exact on_span K U hu hs (T.val.2.2.comp L) (L.comp (reverseMap K))
      (fun x hx hx' ↦ (h x hx hx').2)

theorem raw_compatible_of_probes :
    Compatible K U (cl.comp q) L (fun t ↦ (F t).val.1) T.val.1 := by
  intro x hx z hz
  have ha := chow_compatible_of_probes K U L F T hu hs h x hx (q z) hz
  simpa only [LinearMap.comp_apply, class_apply] using ha

/-- In particular both the readings and the one-sample test are available. -/
theorem stable_of_probes :
    Stable K (U ⊓ LinearMap.ker L) ∧
    Stable K (U ⊓ Submodule.comap L (LinearMap.range cl)) :=
  (exists_compatible_iff K U cl L hu hs).mp
    ⟨_,_,chow_compatible_of_probes K U L F T hu hs h⟩

end HodgeConjecture.ToricTransport

namespace HodgeConjecture.GeometricHodge

open AlgebraicGeometry CategoryTheory SchemeCycles SplitChowCorrespondence SplitResidualProbes
open ToricTransport CycleOperators

variable {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)} {d p : ℕ}
  [SmoothOfRelativeDimension d f] [IsNoetherian X] [LocallyOfFiniteType f]
  (cl : Chow f d p →ₗ[ℚ] Betti f p) (K : Type) [Field K] {I : Type}
  [Fintype I] [DecidableEq I] (L : EndAlgebra K I →ₗ[ℚ] Betti f p)
  (hs : Stable K (residual K I ⊓ (hodgeClasses f d p).comap L))
  {B : Submodule ℚ (Betti f p)}
  (hb : B ≤ LinearMap.range cl) (ht : B ≤ hodgeClasses f d p)
  (hc : hodgeClasses f d p ≤ B ⊔ (residual K I).map L)

local notation "U" => residual K I ⊓ Submodule.comap L (hodgeClasses f d p)
local notation "Q" =>
  rationalClassMap (DimensionFunction.ofLocallyOfFiniteType ℂ X f) ((d : ℤ) - p)

variable
  (F : I → actions
    (rationalClassMap (DimensionFunction.ofLocallyOfFiniteType ℂ X f) ((d : ℤ) - p)) cl)
  (T : actions
    (rationalClassMap (DimensionFunction.ofLocallyOfFiniteType ℂ X f) ((d : ℤ) - p)) cl)
  (h : OnProbesMod K (residual K I ⊓ (hodgeClasses f d p).comap L) L F T)

include hs hb ht hc h

/-- Test the target on a single raw cycle. Stability of the preimage
of the algebraic classes follows from the operator comparisons. -/
theorem at_iff_operator_sample {x : EndAlgebra K I} (hx : x ∈ U) (hfull : FullSample K U x) :
    At f d p cl ↔ ∃ z, cl (Q z) = L x := by
  have hv := stable_of_probes_mod K U L F T inf_le_left hs h
  rw [at_iff_fullSample cl K L hs hb ht hc hv hx hfull]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨z,rfl⟩ := rationalClassMap_surjective _ _ a
    exact ⟨z,ha⟩
  · rintro ⟨z,hz⟩
    exact ⟨_,hz⟩

/-- The same correction works for every full residual input. The cycle
on the right is the remaining existence problem for this fixed comparison. -/
theorem at_iff_corrected_operator_sample :
    ∃ r, RestrictedVariations.SectionOn (filtrationReading f d p) r ((residual K I).map L) ∧
      ∀ x ∈ residual K I, FullSample K (residual K I) x →
        (At f d p cl ↔ ∃ z, cl (Q z) =
          RestrictedVariations.correct (filtrationReading f d p) r (L x)) := by
  obtain ⟨r,hr,he⟩ := signed_correction_square K L hs
  refine ⟨r,hr,?_⟩
  intro x hx hfull
  rw [he x hx, action_signedCorrespondence]
  have hm : signedProjection K U x ∈ U :=
    ((range_signedProjection_iff K U inf_le_left).mpr hs).le
      (LinearMap.mem_range_self (signedProjection K U) x)
  exact at_iff_operator_sample cl K L hs hb ht hc F T h hm
    (fullSample_signedProjection K U inf_le_left hfull)

end HodgeConjecture.GeometricHodge
