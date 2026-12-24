module

public import HodgeConjecture.Realization.Chow.Examples.ToricSupportTests

/-!
# A permutation invariant reading that detects every symmetric pair

Push the actual split Chow correspondence to a point and use a zero
cycle map as a test of the abstract obstruction hypotheses. Every cubic
has degree zero. Every quadratic on distinct labels has degree minus two.
The flip equivariant support can be a constant vertex. No geometric Hodge
comparison or equivariance of that vertex under relabelings is asserted.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.SheetSymmetryTest

open SplitZeroCycles SplitChowCorrespondence SplitResidualProbes
open SplitDiagonalAction SplitResidualObstruction ToricResidualExclusion

variable (K : Type) [Field K] (I : Type) [Fintype I]

/-- Proper pushforward to the singleton, followed by its one coefficient. -/
def total : EndAlgebra K I →ₗ[ℚ] ℚ :=
  (LinearMap.proj ()).comp ((chowCoordinates K Unit ℚ).toLinearMap.comp
    (chowPushforward K ℚ (fun _ : I × I ↦ ())))

variable {I}

theorem total_apply (x : EndAlgebra K I) :
    total K I x = ∑ p, chowCoordinates K (I × I) ℚ x p := by
  change chowCoordinates K Unit ℚ (chowPushforward K ℚ (fun _ : I × I ↦ ()) x) () = _
  rw [chowCoordinates_pushforward]
  simp

theorem total_edge (i j : I) : total K I (edge K i j) = 1 := by
  change chowCoordinates K Unit ℚ
    (chowPushforward K ℚ (fun _ : I × I ↦ ()) (pointCorrespondence K i j)) () = _
  rw [pointCorrespondence, chowPushforward_classMap, pushforward_pointCycle,
    chowCoordinates_pointCycle, Pi.single_eq_same]

/-- Invariance holds on the full Chow group for the actual pullback. -/
theorem total_relabel (σ : Equiv.Perm I) (x : EndAlgebra K I) :
    total K I (chowPullback K ℚ (Equiv.prodCongr σ σ) x) = total K I x := by
  rw [total_apply, total_apply]
  simp only [chowCoordinates_pullback]
  exact Equiv.sum_comp (Equiv.prodCongr σ σ) (chowCoordinates K (I × I) ℚ x)

variable [DecidableEq I] {i j : I}

local notation "cl₀" => (0 : EndAlgebra K I →ₗ[ℚ] ℚ)
local notation "q" => obstruction K cl₀ (total K I)

theorem obstruction_zero_iff (x : EndAlgebra K I) : q x = 0 ↔ total K I x = 0 := by
  rw [obstruction_eq_zero_iff]
  simp [eq_comm]

theorem obstruction_edge_relabel (σ : Equiv.Perm I) (i j : I) :
    q (edge K (σ i) (σ j)) = q (edge K i j) := by
  simp only [obstruction, LinearMap.comp_apply, total_edge]

/-- The residual alone covers the target as soon as there are two labels. -/
theorem total_covers (hij : i ≠ j) : Covers K cl₀ (total K I) ⊤ := by
  intro a _
  apply Submodule.mem_sup_right
  exact ⟨a • edge K i j, Submodule.smul_mem _ _ (edge_mem_residual K hij),
    by rw [map_smul, total_edge, smul_eq_mul, mul_one]⟩

theorem cubic_vanishes (hij : i ≠ j) : q (cubic K i j) = 0 := by
  rw [obstruction_zero_iff, cubic_eq K hij, map_sub, total_edge, total_edge, sub_self]

theorem total_quadratic (hij : i ≠ j) : total K I (quadratic K i j) = -2 := by
  rw [quadratic_eq K hij, map_neg, map_add, total_edge, total_edge, one_add_one_eq_two]

theorem quadratic_survives (hij : i ≠ j) : q (quadratic K i j) ≠ 0 := by
  rw [Ne, obstruction_zero_iff, total_quadratic K hij]
  decide

theorem not_vanishes (hij : i ≠ j) : ¬ Vanishes K cl₀ (total K I) := by
  intro h
  have he := h i j hij
  rw [obstruction_zero_iff, total_edge] at he
  exact one_ne_zero he

theorem vertex_fails_intersection (hij : i ≠ j) :
    ¬ MeetsTranspose K cl₀ (total K I) (ToricSupportTests.vertexSupport K _ _ hij) :=
  fun ht ↦ not_vanishes K hij (vanishes_of_transpose K _ _ _ ht)

end HodgeConjecture.SheetSymmetryTest
