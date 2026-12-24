module

public import HodgeConjecture.Realization.Chow.Examples.SplitResidualVanishing

/-!
# Off-diagonal vanishing modulo the cycle image

The point classes Eᵢⱼ themselves are nonzero. Given a linear comparison L
to a cohomology group H, test their images in H / range(cl). This leaves
the target E and the cycle map cl fixed. Proving the vanishing and
constructing a comparison that accounts for E are separate problems.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.SplitResidualObstruction

open SplitChowCorrespondence SplitResidualProbes SplitDiagonalAction

universe u v w

variable (K : Type u) [Field K] {I : Type u} [Fintype I] [DecidableEq I]
    {Z : Type v} {H : Type w} [AddCommGroup Z] [Module ℚ Z] [AddCommGroup H] [Module ℚ H]
    (cl : Z →ₗ[ℚ] H) (L : EndAlgebra K I →ₗ[ℚ] H)

/-- Only the part of L outside the algebraic image is measured. -/
def obstruction : EndAlgebra K I →ₗ[ℚ] (H ⧸ LinearMap.range cl) :=
  (LinearMap.range cl).mkQ.comp L

/-- Vanishing is exactly the existence of a representative for this image. -/
theorem obstruction_eq_zero_iff (x : EndAlgebra K I) :
    obstruction K cl L x = 0 ↔ ∃ z, cl z = L x := by
  rw [obstruction, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact LinearMap.mem_range

/-- Vanishing is tested on both directions of every unequal pair. -/
def Vanishes : Prop :=
  ∀ i j : I, i ≠ j → obstruction K cl L (edge K i j) = 0

theorem vanishes_iff_residual :
    Vanishes K cl L ↔ (residual K I).map L ≤ LinearMap.range cl := by
  rw [Vanishes, ← vanishes_on_residual_iff_edges]
  constructor
  · rintro h _ ⟨x,hx,rfl⟩
    exact (obstruction_eq_zero_iff K cl L x).mp (h x hx)
  · intro h x hx
    exact (obstruction_eq_zero_iff K cl L x).mpr (h ⟨x,hx,rfl⟩)

/-- Symmetry need only hold after quotienting by the cycle image. -/
theorem vanishes_iff_flips :
    Vanishes K cl L ↔ ∀ (i : I) x,
      obstruction K cl L (conjugate K (flip i) x) = obstruction K cl L x := by
  rw [Vanishes, ← vanishes_on_residual_iff_edges, vanishes_on_residual_iff_flips]

/-- One diagonal orbit tests the entire obstruction, also on two sheets. -/
theorem vanishes_iff_orbit :
    Vanishes K cl L ↔ ∀ t : I → ℚˣ,
      obstruction K cl L (conjugate K t (residualProjection K I (allPairs K I))) = 0 := by
  rw [Vanishes, ← vanishes_on_residual_iff_edges, vanishes_on_residual_iff_orbit]

variable (E : Submodule ℚ H)

/-- The remaining generation input for a specified comparison. -/
def Covers : Prop :=
  E ≤ LinearMap.range cl ⊔ (residual K I).map L

/-- The direction needed for the Hodge target requires no assumption
that the images of arbitrary off-diagonal classes have Hodge type. -/
theorem le_range_of_vanishing (hc : Covers K cl L E) (hv : Vanishes K cl L) :
    E ≤ LinearMap.range cl :=
  le_trans hc (sup_le le_rfl ((vanishes_iff_residual K cl L).mp hv))

/-- A hypothetical nonalgebraic class forces a specific ordered edge
to survive. This implication only needs coverage. The edge need not
represent α itself, nor need it have the prescribed type. -/
theorem exists_nonzero_edge (hc : Covers K cl L E) {α : H} (hα : α ∈ E)
    (hne : (LinearMap.range cl).mkQ α ≠ 0) :
    ∃ i j : I, i ≠ j ∧ obstruction K cl L (edge K i j) ≠ 0 := by
  by_contra h
  have hv : Vanishes K cl L := by
    intro i j hij
    by_contra hne'
    exact h ⟨i,j,hij,hne'⟩
  exact hne (Submodule.Quotient.mk_eq_zero _ |>.mpr
    (le_range_of_vanishing K cl L E hc hv hα))

/-- If the residual images themselves have the prescribed type, this
is an exact reformulation for the specified comparison. -/
theorem le_range_iff (ht : (residual K I).map L ≤ E) :
    E ≤ LinearMap.range cl ↔ Covers K cl L E ∧ Vanishes K cl L := by
  refine ⟨fun h ↦ ⟨le_trans h le_sup_left, ?_⟩, fun h ↦ le_range_of_vanishing K cl L E h.1 h.2⟩
  exact (vanishes_iff_residual K cl L).mpr (ht.trans h)

/-- Without coverage even the zero comparison passes every edge test. -/
theorem zero_vanishes (I : Type u) [Fintype I] [DecidableEq I] :
    Vanishes K cl (0 : EndAlgebra K I →ₗ[ℚ] H) := by
  intro i j _
  exact (obstruction_eq_zero_iff K cl _ _).mpr ⟨0, map_zero cl⟩

end HodgeConjecture.SplitResidualObstruction
