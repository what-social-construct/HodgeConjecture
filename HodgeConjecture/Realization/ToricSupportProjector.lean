module

public import HodgeConjecture.Realization.Betti.SupportProjector
public import HodgeConjecture.Realization.ToricResidueTarget
public import HodgeConjecture.Realization.ToricResidueSigns

/-!
# A projector comparison on opposite toric supports

For a closed rational locus disjoint from its transpose, the first
component can be read after transfer modulo algebraic classes exactly
when all supported classes of either transpose sign transfer algebraically.
Only irreducible loci paired with their own transpose are needed to test
the quadratic and cubic Chow probes.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ToricSupportedComparison

open AlgebraicGeometry CategoryTheory DiagonalToric SingularCochains
open SplitChowCorrespondence SplitChowTranspose SplitResidualProbes
open SplitDiagonalAction SplitResidualObstruction ToricResidualExclusion

variable {I : Type} [DecidableEq I] {k : ℕ} {Z H : Type*}
  [AddCommGroup Z] [Module ℚ Z] [AddCommGroup H] [Module ℚ H]
  (cl : Z →ₗ[ℚ] H) (P : Betti I (k + 1) →ₗ[ℚ] H)

local notation "s" => cohomologyPullback (swap I) (k + 1)
local notation "τ" => DiagonalToric.transpose ℚ

/-- The test is on absolute classes admitting support on the first locus. -/
def TransfersSigns (F : Set (variety ℚ I)) : Prop :=
  ∀ u ∈ LinearMap.range (SingularSupports.forget _ (over F) (k + 1)),
    (s u = u ∨ s u = -u) → P u ∈ LinearMap.range cl

theorem readsLeft_iff_transfersSigns {F : Set (variety ℚ I)}
    (hF : IsClosed F) (hB : IsClosed (over (τ '' F))) (hd : Disjoint (over F) (over (τ '' F))) :
    SingularSupports.ReadsLeft _ (isClosed_over hF) hB hd k cl P ↔ TransfersSigns cl P F := by
  rw [SingularSupports.readsLeft_iff, LinearMap.range_comp]
  constructor
  · intro h u hu hs
    rw [← SingularSupports.inf_range_forget_eq_range_projectedResidue] at h
    refine h ⟨u, ⟨hu, ?_⟩, rfl⟩
    have hv := swap_supported hu
    rcases hs with h | h
    · rwa [h] at hv
    · rw [h] at hv
      exact (Submodule.neg_mem_iff _).mp hv
  · rintro h _ ⟨u, hu, rfl⟩
    let d := projectedResidueSignEquiv (isClosed_over hF) hB hd k
    obtain ⟨⟨a,b⟩, hab⟩ := d.symm.surjective ⟨u, hu⟩
    have he : a.val + b.val = u := congrArg Subtype.val hab
    rw [← he, map_add]
    exact (LinearMap.range cl).add_mem (h _ a.property.1 (.inl a.property.2))
      (h _ b.property.1 (.inr b.property.2))

/-- This family of tests is independent of any proposed comparison or
choice of support assignment. -/
def TransfersOpposites : Prop :=
  ∀ (F : Set (variety ℚ I)), IsClosed F → IsIrreducible F → Disjoint F (τ '' F) →
    TransfersSigns cl P F

theorem transfersOpposites_of_transfer (hp : TransfersResidues cl P) :
    TransfersOpposites cl P := by
  intro F hF _ hd
  have hB : IsClosed (over (τ '' F)) := by
    rw [← swap_preimage]
    exact (isClosed_over hF).preimage (swap I).hom.continuous
  have hdis : Disjoint (over F) (over (τ '' F)) :=
    Set.disjoint_left.mpr fun _ hu hv ↦ Set.disjoint_left.mp hd hu hv
  rw [← readsLeft_iff_transfersSigns cl P hF hB hdis, SingularSupports.readsLeft_iff]
  exact hp F hF _ hB hdis

variable (K : Type) [Field K] [Fintype I] (L : EndAlgebra K I →ₗ[ℚ] H)
  {Y : Scheme.{0}} [IrreducibleSpace Y] (S : ToricResidualExclusion.Support K cl L Y)
  (D : Comparison K cl L S (k + 1))

local notation "q" => obstruction K cl L

theorem signed_vanishes (hp : TransfersOpposites cl D.transfer)
    {i j : I} (hij : i ≠ j) {x : EndAlgebra K I} (hx : x ∈ residual K I)
    (hf : q (conjugate K (SplitDiagonalAction.flip i) x) = -q x)
    (hr : reverseMap K x = x ∨ reverseMap K x = -x) : q x = 0 := by
  by_contra ha
  have hirr : IsIrreducible (locus K cl L S ha) := by
    apply IsIrreducible.closure
    simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ Y).image (S.point _ ha)
        (S.point _ ha).continuous.continuousOn
  have h := hp _ isClosed_closure hirr (probe_disjoint K cl L S hij hx hf ha)
    _ (D.supported x hx ha) (by
      rw [← D.reverse x hx]
      rcases hr with r | r
      · exact .inl (congrArg D.realize r)
      · exact .inr ((congrArg D.realize r).trans (map_neg _ _)))
  have he := (LinearMap.range cl).add_mem (D.compare x hx) h
  rw [sub_add_cancel] at he
  exact ha ((obstruction_eq_zero_iff K cl L x).mpr he)

theorem vanishes_of_opposites (hp : TransfersOpposites cl D.transfer) :
    Vanishes K cl L := by
  intro i j hij
  have hq : q (quadratic K i j) = 0 := by
    refine signed_vanishes cl K L S D hp hij
      (meet_mem_residual K (probe_mem_residual K i) _) ?_ (.inl (reverse_quadratic K hij))
    rw [quadratic_eq K hij, map_neg, map_add, map_neg, map_add, flip_edge K cl L hij,
      flip_reverse_edge K cl L hij, map_neg, map_add, neg_add]
    simp only [neg_neg]
  have hc : q (cubic K i j) = 0 := by
    refine signed_vanishes cl K L S D hp hij
      (meet_mem_residual K (meet_mem_residual K (probe_mem_residual K i) _) _)
      ?_ (.inr (reverse_cubic K hij))
    rw [cubic_eq K hij, map_sub, map_sub, flip_reverse_edge K cl L hij, flip_edge K cl L hij,
      map_sub, neg_sub, neg_sub_neg]
  rw [edge_reconstruction K hij, map_smul, map_add, hq, hc, add_zero, smul_zero]

end HodgeConjecture.ToricSupportedComparison

namespace HodgeConjecture.GeometricHodge

open AlgebraicGeometry CategoryTheory SplitChowCorrespondence SplitResidualObstruction
open ToricSupportedComparison

/-- The restricted test only uses irreducible loci and their transposes. -/
theorem at_of_toric_opposites {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)} {d p k : ℕ}
    [SmoothOfRelativeDimension d f] [IsNoetherian X] [LocallyOfFiniteType f]
    (cl : Chow f d p →ₗ[ℚ] Betti f p)
    (K : Type) [Field K] {I : Type} [Fintype I] [DecidableEq I]
    (L : EndAlgebra K I →ₗ[ℚ] Betti f p)
    {Y : Scheme.{0}} [IrreducibleSpace Y] (S : ToricResidualExclusion.Support K cl L Y)
    (D : Comparison K cl L S (k + 1)) (hc : Covers K cl L (hodgeClasses f d p))
    (hp : TransfersOpposites cl D.transfer) : At f d p cl :=
  at_of_offDiagonal_vanishing cl K L hc (vanishes_of_opposites cl K L S D hp)

end HodgeConjecture.GeometricHodge
