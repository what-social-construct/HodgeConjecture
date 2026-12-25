module

public import HodgeConjecture.LinearAlgebra.ResidualTransport
public import HodgeConjecture.Realization.Betti.QuadricResidualProbe
public import HodgeConjecture.Realization.Betti.QuadricRulingTransport
public import HodgeConjecture.Realization.Chow.ResidualCoverage
public import HodgeConjecture.Realization.Betti.QuadricSpecialization
import Mathlib.Tactic.Module

/-!
# The vanishing summand of the quadric

Compare the sign projector for scheme pushforward with the Betti sign
projector. The conjugation graph supplies a lift on this summand alone.
The final comparisons use the ruling identification with singular homology.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricResidualTransport

open ProjectiveLineProductBetti ProjectiveLineProductGraph
open ProjectiveLineProductChowFiberRealization
open ProjectiveLineConjugation (pointMap)
open QuadricReflection QuadricRulingHomology QuadricSpecialization QuadricRulingPush
open InvolutionSplitting LinearMap

theorem alg_idempotent : IsIdempotentElem (sign push) := by
  have h : Function.Involutive push := by
    intro c
    obtain ⟨⟨a, b⟩, rfl⟩ := fiberChowSection_surjective c
    rw [push_section, push_section]
  exact (projections h).2.1

theorem square (c : Chow) :
    ordinaryChowCycleClass (sign push c) = sign swap (ordinaryChowCycleClass c) :=
  sign_natural _ realize_push c

/-- Compute the source summand by generation on Chow and the geometric exchange. -/
theorem alg_range : range (sign push) = Submodule.span ℚ {signedRulings} := by
  ext c
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨d, rfl⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := fiberChowSection_surjective d
    refine ⟨(b - a) / 2, ?_⟩
    rw [InvolutionSplitting.sign_apply, push_section]
    simp only [signedRulings, fiberChowSection, LinearMap.coe_mk, AddHom.coe_mk]
    module
  · rintro ⟨a, rfl⟩
    refine ⟨a • signedRulings, ?_⟩
    rw [map_smul, InvolutionSplitting.sign_apply, signedRulings, map_sub, push_second, push_first]
    module

/-- One graph reading gives a cycle for each projected Betti class. -/
theorem coverage : range (sign swap) ≤ range ordinaryChowCycleClass := by
  rintro _ ⟨z, rfl⟩
  exact ⟨_, QuadricResidualProbe.chow z⟩

theorem betti_image :
    range (sign swap) = (range (sign push)).map ordinaryChowCycleClass :=
  (ResidualTransport.range_eq_map_iff (projections swap_involutive).2.1 square).mpr coverage

/-- Uniqueness on the projected Chow line uses the nonzero signed class. -/
theorem faithful : Disjoint (range (sign push)) (ker ordinaryChowCycleClass) := by
  rw [alg_range, Submodule.disjoint_def]
  intro c hc hz
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hc
  rw [mem_ker, map_smul] at hz
  have ha := (smul_eq_zero.mp hz).resolve_right delta_ne_zero
  rw [ha, zero_smul]

def bettiEquiv : range (sign push) ≃ₗ[ℚ] range (sign swap) :=
  ResidualTransport.equiv (projections swap_involutive).2.1 square coverage faithful

theorem bettiEquiv_apply (c : range (sign push)) :
    (bettiEquiv c).val = ordinaryChowCycleClass c.val := rfl

theorem bettiEquiv_symm (z : range (sign swap)) :
    (bettiEquiv.symm z).val = (-test pointMap z.val / 2) • signedRulings := by
  have hz := (LinearMap.IsIdempotentElem.mem_range_iff
    (projections swap_involutive).2.1).mp z.property
  apply (LinearMap.disjoint_ker_iff_injOn.mp faithful) (bettiEquiv.symm z).property
  · rw [SetLike.mem_coe, alg_range, Submodule.mem_span_singleton]
    exact ⟨_, rfl⟩
  · rw [← bettiEquiv_apply, LinearEquiv.apply_symm_apply, QuadricResidualProbe.chow, hz]

/-- The contraction expressed in cohomology coordinates. -/
theorem specialize_comparison :
    ker specialize = range (sign swap) ∧
      range (sign swap) = (range (sign push)).map ordinaryChowCycleClass :=
  ⟨specialize_kernel.trans sign_range_delta.symm, betti_image⟩

/-- The actual singular homology contraction, with monodromy on the smooth fiber. -/
theorem sp_comparison :
    ker sp = range (sign T) ∧
      range (sign T) = (range (sign push)).map
        (rulings.toLinearMap.comp ordinaryChowCycleClass) := by
  refine ⟨sp_sign, ?_⟩
  rw [Submodule.map_comp, ← betti_image, sign_range_delta, ← sp_sign, sp_kernel,
    Submodule.map_span, Set.image_singleton]
  change _ = Submodule.span ℚ {rulings delta}
  rw [rulings_delta]

section Covers

open QuadricRulingRepresentatives (Plane betti)
open QuadricResidualPairs (alt residual_alt residual_off reversePair_neg_iff)
open QuadricRulingTransport (specialization_iff_alternating)
open QuadricSheetExchange SplitResidualObstruction

/-- The cover with zero cycle map gives equality on the preimage of
any target. The target may be strictly smaller than the residual plane. -/
theorem restricted_image (E : Submodule ℚ ProductH2) :
    E = (Plane ⊓ E.comap betti).map betti := by
  let z : Module.End ℚ ProductH2 := 0
  have hc : Covers ℂ z betti E :=
    le_trans le_top (show ⊤ ≤ _ from QuadricRulingTransport.covers z)
  have hb : range z ≤ E := by simp [z]
  have he := (covers_iff_eq_sup ℂ z betti E hb).mp hc
  rw [show z = 0 from rfl, range_zero, bot_sup_eq, ← range_residual_eq] at he
  exact he

/-- Taking the preimage of the specialization kernel cuts the plane to one line. -/
theorem alternating_source :
    Plane ⊓ (ker specialize).comap betti = Submodule.span ℚ {alt} := by
  have ha : alt ∈ Plane := ⟨alt, residual_alt⟩
  ext x
  constructor
  · rintro ⟨hx, hz⟩
    exact (reversePair_neg_iff hx).mp ((specialization_iff_alternating hx).mp hz)
  · intro hx
    have hp : x ∈ Plane := ((Submodule.span_singleton_le_iff_mem alt Plane).mpr ha) hx
    exact ⟨hp, (specialization_iff_alternating hp).mpr ((reversePair_neg_iff hp).mpr hx)⟩

/-- Projecting all pairs gives the same image as restricting to the alternating line. -/
theorem projected_image :
    (SplitResidualProbes.residual ℂ Bool).map ((sign swap).comp betti) = ker specialize := by
  have htop : Plane.map betti = ⊤ := by
    simpa using (restricted_image ⊤).symm
  rw [Submodule.map_comp, ← range_residual_eq, htop, Submodule.map_top, specialize_comparison.1]

/-- The two edge tests after projection detect precisely coverage of the kernel. -/
theorem kernel_iff_vanishes {Z : Type*} [AddCommGroup Z] [Module ℚ Z]
    (cl : Z →ₗ[ℚ] ProductH2) :
    ker specialize ≤ range cl ↔ Vanishes ℂ cl ((sign swap).comp betti) := by
  apply le_range_iff_vanishes_of_covers
  · rw [Covers, projected_image]
    exact le_sup_right
  · rw [projected_image]
    exact le_sup_right

/-- The unprojected comparison fails the reverse inclusion for the zero cycle map. -/
theorem full_not_le_kernel : ¬ Plane.map betti ≤ ker specialize := by
  intro h
  have hx : SplitResidualProbes.quadratic ℂ false true ∈ Plane := by
    rw [quadratic_eq_neg_off]
    exact Plane.neg_mem ⟨_, residual_off⟩
  exact QuadricRulingTransport.quadratic_specialization (h ⟨_, hx, rfl⟩)

end Covers

end HodgeConjecture.QuadricResidualTransport
