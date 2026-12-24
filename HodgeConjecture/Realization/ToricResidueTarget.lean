module

public import HodgeConjecture.Realization.Chow.ToricSupportedComparison
public import HodgeConjecture.Realization.GeometricHodgeBridge

/-!
# A toric residue criterion for the geometric Hodge target

The uniform transfer test is phrased for the toric variety independently
of any residual, quotient candidate or support assignment. Only one
component of each complement residue needs to transfer algebraically.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ToricSupportedComparison

open AlgebraicGeometry DiagonalToric SplitChowCorrespondence ToricResidualExclusion

variable {I : Type} [DecidableEq I] {Z H : Type*} [AddCommGroup Z] [Module ℚ Z]
  [AddCommGroup H] [Module ℚ H] {k : ℕ}
  (cl : Z →ₗ[ℚ] H)

/-- A condition on the transfer alone. Test the first component on
complex points above a rational closed locus against a disjoint closed
support. Neither the test scheme nor the split comparison enters here. -/
def TransfersResidues (P : Betti I (k + 1) →ₗ[ℚ] H) : Prop :=
  ∀ (F : Set (variety ℚ I)) (hF : IsClosed F)
    (B : Set (Point I)) (hB : IsClosed B) (hd : Disjoint (over F) B),
    LinearMap.range (P.comp (SingularSupports.projectedResidue _
      (isClosed_over hF) hB hd k)) ≤ LinearMap.range cl

variable (K : Type) [Field K] [Fintype I] (L : EndAlgebra K I →ₗ[ℚ] H)
    {Y : Scheme.{0}} (S : ToricResidualExclusion.Support K cl L Y)
    (D : Comparison K cl L S (k + 1))

theorem algebraicResidues_of_transfer (hP : TransfersResidues cl D.transfer) :
    AlgebraicResidues K cl L S D := by
  intro x hx ha hb hd
  exact hP (locus K cl L S hb) isClosed_closure _ (opposite_closed K cl L S ha) hd

end HodgeConjecture.ToricSupportedComparison

namespace HodgeConjecture.GeometricHodge

open AlgebraicGeometry CategoryTheory SplitChowCorrespondence SplitChowTranspose
open SplitResidualProbes SplitResidualObstruction ToricResidualExclusion
open ToricSupportedComparison

variable {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)} {d p : ℕ}
  [SmoothOfRelativeDimension d f] [IsNoetherian X] [LocallyOfFiniteType f]
  (cl : Chow f d p →ₗ[ℚ] Betti f p)
  (K : Type) [Field K] {I : Type} [Fintype I] [DecidableEq I]
  (L : EndAlgebra K I →ₗ[ℚ] Betti f p)
  {Y : Scheme.{0}} [IrreducibleSpace Y] (S : ToricResidualExclusion.Support K cl L Y)
  {k : ℕ} (D : Comparison K cl L S (k + 1))

/-- Every hypothetical failure forces a nonalgebraic projected residue
on the complex toric model, even without assuming the transfer test. -/
theorem counterexample_forces_toric_residue (hc : Covers K cl L (hodgeClasses f d p))
    {α : Betti f p} (h : Counterexample cl α) :
    ∃ x ∈ residual K I, ∃ (ha : obstruction K cl L x ≠ 0)
      (hb : obstruction K cl L (reverseMap K x) ≠ 0)
      (hd : Disjoint (carrier K cl L S hb) (opposite K cl L S ha)),
      ∃ b, D.transfer (SingularSupports.projectedResidue _
        (carrier_closed K cl L S hb) (opposite_closed K cl L S ha) hd k b) ∉ LinearMap.range cl := by
  obtain ⟨x,hx,ha,hb,hd⟩ := counterexample_forces_separation cl K L S hc h
  have hdis : Disjoint (carrier K cl L S hb) (opposite K cl L S ha) :=
    Set.disjoint_left.mpr fun _ hu hv ↦ Set.disjoint_left.mp hd hu hv
  exact ⟨x,hx,ha,hb,hdis,nonalgebraic_residue_of_separation K cl L S D hx ha hb hdis⟩

theorem at_of_toric_residues (hc : Covers K cl L (hodgeClasses f d p))
    (hp : AlgebraicResidues K cl L S D) : At f d p cl :=
  at_of_transpose_intersection cl K L S hc (meetsTranspose_of_algebraicResidues K cl L S D hp)

theorem at_of_toric_transfer (hc : Covers K cl L (hodgeClasses f d p))
    (hp : TransfersResidues cl D.transfer) : At f d p cl :=
  at_of_toric_residues cl K L S D hc (algebraicResidues_of_transfer cl K L S D hp)

end HodgeConjecture.GeometricHodge
