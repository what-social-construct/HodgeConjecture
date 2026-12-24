module

public import HodgeConjecture.Realization.Chow.TateGraphProjector

/-!
# The two mixed blocks of the cycle-class comparison

For a candidate Chow class z and prescribed Betti class α, the graph
projectors split the source and target of id × cl. One mixed block always
vanishes. The other measures the exact error cl z − α. This calculation
uses the underlying rational modules and supplies no candidate z.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace HodgeConjecture.ClassGraphProjector

variable {Z H : Type*} [AddCommGroup Z] [Module ℚ Z] [AddCommGroup H] [Module ℚ H]
    (cl : Z →ₗ[ℚ] H) (z : Z) (α : H)

/-- Keep the marked rational line and realize the cycle factor. -/
def comparison : ℚ × Z →ₗ[ℚ] ℚ × H :=
  (LinearMap.id : ℚ →ₗ[ℚ] ℚ).prodMap cl

@[simp]
theorem comparison_apply (t : ℚ) (x : Z) : comparison cl (t, x) = (t, cl x) := rfl

/-- The source complement has zero first coordinate. -/
theorem graph_from_complement_zero :
    (operator α).comp ((comparison cl).comp (1 - operator z)) = 0 := by
  apply LinearMap.ext
  rintro ⟨t,x⟩
  change (t - t, (t - t) • α) = (0, 0)
  rw [sub_self, zero_smul]

/-- The opposite mixed block measures the error in the prescribed class. -/
theorem complement_from_graph_apply (t : ℚ) (x : Z) :
    ((1 - operator α).comp ((comparison cl).comp (operator z))) (t,x) =
      (0, t • (cl z - α)) := by
  change (t - t, cl (t • z) - t • α) = _
  rw [sub_self, map_smul, smul_sub]

theorem complement_from_graph_zero_iff :
    (1 - operator α).comp ((comparison cl).comp (operator z)) = 0 ↔ cl z = α := by
  constructor
  · intro h
    have hv := complement_from_graph_apply cl z α 1 0
    rw [h, LinearMap.zero_apply, one_smul] at hv
    exact sub_eq_zero.mp (congrArg Prod.snd hv.symm)
  · intro h
    apply LinearMap.ext
    rintro ⟨t,x⟩
    rw [complement_from_graph_apply, h, sub_self, smul_zero]
    rfl

theorem intertwines_iff :
    (comparison cl).comp (operator z) = (operator α).comp (comparison cl) ↔ cl z = α := by
  constructor
  · intro h
    have hv := LinearMap.congr_fun h (1, 0)
    simp only [LinearMap.comp_apply, operator_apply, comparison_apply, one_smul] at hv
    exact congrArg Prod.snd hv
  · intro h
    apply LinearMap.ext
    rintro ⟨t,x⟩
    rw [LinearMap.comp_apply, operator_apply, comparison_apply, map_smul, h,
      LinearMap.comp_apply, comparison_apply, operator_apply]

theorem fixed_iff : operator α (1, cl z) = (1, cl z) ↔ cl z = α := by
  rw [operator_apply, one_smul]
  exact ⟨fun h ↦ (congrArg Prod.snd h).symm, fun h ↦ congrArg (Prod.mk (1 : ℚ)) h.symm⟩

/-- Full coverage of the fixed target is precisely existence of a cycle
killing the remaining mixed block for each rational Hodge class. -/
theorem rationalHodgeConjectureAt_iff_mixed_zero (M : RationalHodgeCycleClassModel Z H) :
    RationalHodgeConjectureAt M ↔ ∀ α : H, IsRationalHodgeClass M α →
      ∃ z : Z, (1 - operator α).comp ((comparison M.cycleClass).comp (operator z)) = 0 := by
  simp only [rationalHodgeConjectureAt_iff, complement_from_graph_zero_iff]

end HodgeConjecture.ClassGraphProjector

end
