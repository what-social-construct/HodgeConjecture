module

public import HodgeConjecture.LinearAlgebra.RestrictedVariations
public import HodgeConjecture.Realization.Chow.Examples.SplitCommonFixed
public import HodgeConjecture.Realization.Chow.SplitResidualObstruction

/-!
# Off-diagonal comparisons after restricting to a kernel

One linear map on the readings must work for every ordered edge.
The corrected comparison can also be tested by any family of diagonal
actions separating the labels.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.SplitResidualObstruction

open SplitChowCorrespondence SplitResidualProbes RestrictedVariations

universe u

variable (K : Type u) [Field K] {I : Type u} [Fintype I] [DecidableEq I]
  {Z H W : Type*} [AddCommGroup Z] [Module ℚ Z] [AddCommGroup H] [Module ℚ H]
  [AddCommGroup W] [Module ℚ W] (cl : Z →ₗ[ℚ] H) (L : EndAlgebra K I →ₗ[ℚ] H)
  (w : H →ₗ[ℚ] W)

/-- One simultaneous factorization takes account of all cancellations,
including those between edges with nonzero readings. -/
theorem le_iff_edge_factor :
    (residual K I).map L ⊓ LinearMap.ker w ≤ LinearMap.range cl ↔
      ∃ g : W →ₗ[ℚ] H ⧸ LinearMap.range cl, ∀ i j : I, i ≠ j →
        obstruction K cl L (edge K i j) = g (w (L (edge K i j))) := by
  rw [le_iff_factor w]
  refine exists_congr fun g ↦ ?_
  let F := obstruction K cl L - g.comp (w.comp L)
  rw [show (∀ i j : I, i ≠ j → obstruction K cl L (edge K i j) =
      g (w (L (edge K i j)))) ↔ ∀ i j : I, i ≠ j → F (edge K i j) = 0 by
        simp only [F, LinearMap.sub_apply, LinearMap.comp_apply, sub_eq_zero],
      ← SplitDiagonalAction.vanishes_on_residual_iff_edges]
  constructor
  · intro h x hx
    exact sub_eq_zero.mpr (h _ ⟨x, hx, rfl⟩)
  · rintro h _ ⟨x, hx, rfl⟩
    exact sub_eq_zero.mp (h x hx)

variable (r : W →ₗ[ℚ] H)

/-- Correcting before the ordered edge test captures exactly the
intersection. The correction can be chosen before supplying cl. -/
theorem le_iff_corrected_edges (hr : SectionOn w r ((residual K I).map L)) :
    (residual K I).map L ⊓ LinearMap.ker w ≤ LinearMap.range cl ↔
      Vanishes K cl ((correct w r).comp L) := by
  rw [vanishes_iff_residual, Submodule.map_comp, map_correct w r hr]

theorem vanishes_iff_separating_actions {ι : Type*} (t : ι → I → ℚˣ)
    (sep : Function.Injective (fun i s ↦ t s i)) :
    Vanishes K cl L ↔ ∀ s x, obstruction K cl L (SplitCommonFixed.action K t s x) =
      obstruction K cl L x := by
  rw [Vanishes, ← SplitDiagonalAction.vanishes_on_residual_iff_edges,
    ← (SplitCommonFixed.variations_eq_iff K t).mpr sep]
  change CommonFixed.variations (SplitCommonFixed.action K t) ≤
    LinearMap.ker (obstruction K cl L) ↔ _
  rw [CommonFixed.variations, iSup_le_iff]
  refine forall_congr' fun s ↦ ?_
  rw [LinearMap.range_le_ker_iff, LinearMap.ext_iff]
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub,
    LinearMap.zero_apply, sub_eq_zero]
  exact forall_congr' fun _ ↦ eq_comm

end HodgeConjecture.SplitResidualObstruction
