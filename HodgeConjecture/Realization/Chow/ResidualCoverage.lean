module

public import HodgeConjecture.LinearAlgebra.ResidualTransport
public import HodgeConjecture.Realization.Chow.SplitResidualObstruction

/-!
# Both inclusions for a split residual comparison

A cover sees every target class in the quotient by the cycle image.
One can either check the reverse inclusion there, or restrict the
off-diagonal comparison to the preimage of the target.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.SplitResidualObstruction

open SplitChowCorrespondence SplitResidualProbes ResidualTransport

universe u v w

variable (K : Type u) [Field K] {I : Type u} [Fintype I] [DecidableEq I]
    {Z : Type v} {H : Type w} [AddCommGroup Z] [Module ℚ Z] [AddCommGroup H] [Module ℚ H]
    (cl : Z →ₗ[ℚ] H) (L : EndAlgebra K I →ₗ[ℚ] H) (E : Submodule ℚ H)

theorem covers_iff_map_le :
    Covers K cl L E ↔
      E.map (LinearMap.range cl).mkQ ≤ (residual K I).map (obstruction K cl L) := by
  rw [obstruction, Submodule.map_comp, map_mkQ_le_iff]
  rfl

theorem map_eq_obstruction_iff :
    E.map (LinearMap.range cl).mkQ = (residual K I).map (obstruction K cl L) ↔
      Covers K cl L E ∧ (residual K I).map L ≤ LinearMap.range cl ⊔ E := by
  rw [obstruction, Submodule.map_comp, map_mkQ_eq_iff]
  rfl

/-- With both inclusions in the quotient, all ordered edge tests are exact. -/
theorem le_range_iff_vanishes_of_covers (hc : Covers K cl L E)
    (hr : (residual K I).map L ≤ LinearMap.range cl ⊔ E) :
    E ≤ LinearMap.range cl ↔ Vanishes K cl L :=
  (le_iff_of_mutual_cover hc hr).trans (vanishes_iff_residual K cl L).symm

/-- The reverse inclusion is automatic for the subspace of residual
combinations whose realizations have the target type. -/
theorem covers_iff_eq_sup (hb : LinearMap.range cl ≤ E) :
    Covers K cl L E ↔
      E = LinearMap.range cl ⊔ ((residual K I) ⊓ E.comap L).map L := by
  rw [← Submodule.map_inf_eq_map_inf_comap]
  exact cover_iff_eq_sup_inf hb

/-- A single cover suffices when testing all residual combinations that
land in the target. Individual edges need not land there. -/
theorem le_range_iff_on_target (hc : Covers K cl L E) (hb : LinearMap.range cl ≤ E) :
    E ≤ LinearMap.range cl ↔
      ∀ x ∈ residual K I, L x ∈ E → obstruction K cl L x = 0 := by
  have h := le_iff_inf_le_of_cover (show E ≤ LinearMap.range cl ⊔ (residual K I).map L from hc)
  rw [sup_eq_right.mpr hb, Submodule.map_inf_eq_map_inf_comap] at h
  refine h.trans ⟨fun ht x hx he ↦ ?_, ?_⟩
  · exact (obstruction_eq_zero_iff K cl L x).mpr (ht ⟨x, ⟨hx, he⟩, rfl⟩)
  · rintro ht _ ⟨x, ⟨hx, he⟩, rfl⟩
    exact (obstruction_eq_zero_iff K cl L x).mp (ht x hx he)

end HodgeConjecture.SplitResidualObstruction
