module

public import HodgeConjecture.Realization.Chow.Examples.SplitDiagonalOrbit

/-!
# When a linear map kills the off-diagonal correspondences

Each ordered point-pair class is nonzero in the rational Chow algebra.
For a specified linear map, vanishing on the full residual is equivalent
to vanishing on unequal ordered pairs, invariance under each single-label
sign change, or vanishing on one orbit. The target needs no group action.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.SplitDiagonalAction

open SplitChowCorrespondence SplitResidualProbes

universe u

variable (K : Type u) [Field K] {I : Type u} [Fintype I] [DecidableEq I]

/-- In particular, unequal ordered pairs are nonzero Chow classes. -/
theorem edge_ne_zero (i j : I) : edge K i j ≠ 0 := by
  intro h
  have he := edge_entries K i j i j
  rw [h, map_zero, Matrix.zero_apply, ite_eq_left ⟨rfl,rfl⟩] at he
  exact zero_ne_one he

theorem edge_mem_residual {i j : I} (h : i ≠ j) : edge K i j ∈ residual K I := by
  rw [mem_residual_iff]
  intro s
  rw [edge_entries]
  exact ite_eq_right fun v ↦ h (v.1.trans v.2.symm)

variable {W : Type*} [AddCommGroup W] [Module ℚ W] (F : EndAlgebra K I →ₗ[ℚ] W)

/-- All unequal ordered pairs together test the entire residual. -/
theorem vanishes_on_residual_iff_edges :
    (∀ x ∈ residual K I, F x = 0) ↔
      ∀ i j : I, i ≠ j → F (edge K i j) = 0 := by
  refine ⟨fun h i j hij ↦ h _ (edge_mem_residual K hij), ?_⟩
  intro h x hx
  rw [expand_edges K x, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul]
  by_cases hij : i = j
  · subst j
    rw [(mem_residual_iff K x).mp hx, zero_smul]
  · rw [h i j hij, smul_zero]

/-- Single-label sign changes suffice to test invariance of the map. -/
theorem vanishes_on_residual_iff_flips :
    (∀ x ∈ residual K I, F x = 0) ↔
      ∀ (i : I) (x : EndAlgebra K I), F (conjugate K (flip i) x) = F x := by
  constructor
  · intro h i x
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply h
    rw [mem_residual_iff]
    intro j
    rw [map_sub, Matrix.sub_apply, conjugate_entries, div_self (Units.ne_zero _), one_mul,
      sub_self]
  · intro h x hx
    rw [← range_residualProjection] at hx
    obtain ⟨y,rfl⟩ := hx
    have hv := congrArg F (sum_flip_differences K y)
    simp only [map_sum, map_sub, h, sub_self, Finset.sum_const_zero, map_smul] at hv
    exact (smul_eq_zero.mp hv.symm).resolve_left (by decide)

/-- The orbit of the all-pairs class after deleting its diagonal also suffices. -/
theorem vanishes_on_residual_iff_orbit :
    (∀ x ∈ residual K I, F x = 0) ↔
      ∀ t : I → ℚˣ, F (conjugate K t (residualProjection K I (allPairs K I))) = 0 := by
  simpa only [LinearMap.zero_apply] using (agree_on_orbit_iff K F 0).symm

end HodgeConjecture.SplitDiagonalAction

end
