module

public import HodgeConjecture.Geometry.DiagonalComplexPoints
public import HodgeConjecture.Realization.Betti.DisjointSupportResidue
public import HodgeConjecture.Realization.Betti.SingularSupportsPullback
public import HodgeConjecture.Realization.Chow.ToricTransposeExclusion

/-!
# Transpose intersection from Betti classes on the diagonal toric variety

Use the analytic point space of the complex model, with its own
transposition and its projection to the rational model. A comparison
assigns Betti classes on this fixed space to split Chow correspondences.
It only has to recover the proposed target map modulo algebraic classes.

If the reversed supports separate, the reversed Betti class is the
projection of a complement residue. It is enough for the transfer of
these projected residues to be algebraic. No transpose action on the
target cohomology or on its algebraic quotient is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ToricSupportedComparison

open AlgebraicGeometry CategoryTheory DiagonalToric
open SplitChowCorrespondence SplitChowTranspose SplitResidualProbes
open SplitResidualObstruction ToricResidualExclusion

variable {I : Type} [DecidableEq I]

/-- Take analytic complex points over a rational Zariski locus. -/
def over (D : Set (variety ℚ I)) : Set (Point I) := rationalPointImage ⁻¹' D

theorem isClosed_over {D : Set (variety ℚ I)} (h : IsClosed D) :
    IsClosed (over D) := h.preimage continuous_rationalPointImage

def swap (I : Type) [DecidableEq I] :
    SingularSupports.space (Point I) ⟶ SingularSupports.space (Point I) :=
  TopCat.ofHom ⟨pointTranspose,continuous_pointTranspose⟩

theorem swap_twice (I : Type) [DecidableEq I] : swap I ≫ swap I = 𝟙 _ := by
  ext p : 1
  exact pointTranspose_twice p

/-- The reversal of a rational locus is precisely the preimage under
the continuous involution on the complex point space. -/
theorem swap_preimage (D : Set (variety ℚ I)) :
    swap I ⁻¹' over D = over (DiagonalToric.transpose ℚ '' D) := by
  ext p
  change rationalPointImage (pointTranspose p) ∈ D ↔
    rationalPointImage p ∈ DiagonalToric.transpose ℚ '' D
  rw [rationalPointImage_transpose]
  have ht (x : variety ℚ I) : DiagonalToric.transpose ℚ (DiagonalToric.transpose ℚ x) = x := by
    change (DiagonalToric.transpose ℚ ≫ DiagonalToric.transpose ℚ) x = x
    rw [transpose_twice]
    rfl
  exact ⟨fun h ↦ ⟨_,h,ht _⟩, by rintro ⟨x,hx,e⟩; rwa [← e, ht]⟩

abbrev Betti (I : Type) [DecidableEq I] (m : ℕ) :=
  SingularCochains.Cohomology (SingularSupports.space (Point I)) m

/-- Pull back a class with support along the actual transposition. -/
theorem swap_supported {D : Set (variety ℚ I)} {m : ℕ} {u : Betti I m}
    (hu : u ∈ LinearMap.range (SingularSupports.forget _ (over D) m)) :
    SingularCochains.cohomologyPullback (swap I) m u ∈
      LinearMap.range (SingularSupports.forget _ (over (DiagonalToric.transpose ℚ '' D)) m) := by
  obtain ⟨z,rfl⟩ := hu
  exact ⟨SingularSupportsPullback.pullback (swap I) (swap_preimage D).le m z,
    LinearMap.congr_fun (SingularSupportsPullback.pullback_forget (swap I)
      (swap_preimage D).le m) z⟩

variable (K : Type) [Field K] [Fintype I]
  {Z H : Type*} [AddCommGroup Z] [Module ℚ Z] [AddCommGroup H] [Module ℚ H]
  (cl : Z →ₗ[ℚ] H) (L : EndAlgebra K I →ₗ[ℚ] H)
  {Y : Scheme.{0}} (S : ToricResidualExclusion.Support K cl L Y)

local notation "q" => obstruction K cl L

/-- These data are geometric inputs to the criterion. The fixed toric
space, projection, and continuous swap are constructed above. -/
structure Comparison (m : ℕ) where
  realize : EndAlgebra K I →ₗ[ℚ] Betti I m
  transfer : Betti I m →ₗ[ℚ] H
  compare : ∀ x ∈ residual K I, L x - transfer (realize x) ∈ LinearMap.range cl
  reverse : ∀ x ∈ residual K I, realize (reverseMap K x) =
    SingularCochains.cohomologyPullback (swap I) m (realize x)
  supported : ∀ x ∈ residual K I, ∀ h : q x ≠ 0, realize x ∈
    LinearMap.range (SingularSupports.forget _ (over (locus K cl L S h)) m)

variable {k : ℕ} (D : Comparison K cl L S (k + 1))

/-- The closed support associated with a nonzero obstruction. -/
abbrev carrier {a : H ⧸ LinearMap.range cl} (h : a ≠ 0) := over (locus K cl L S h)

abbrev opposite {a : H ⧸ LinearMap.range cl} (h : a ≠ 0) :=
  over (DiagonalToric.transpose ℚ '' locus K cl L S h)

theorem carrier_closed {a : H ⧸ LinearMap.range cl} (h : a ≠ 0) :
    IsClosed (carrier K cl L S h) := isClosed_over isClosed_closure

theorem opposite_closed {a : H ⧸ LinearMap.range cl} (h : a ≠ 0) :
    IsClosed (opposite K cl L S h) := by
  unfold opposite
  rw [← swap_preimage]
  exact (carrier_closed K cl L S h).preimage (swap I).hom.continuous

/-- For separated supports the reversed class is an actual projected
residue. The sign and the equality before transfer are both specified. -/
theorem separated_is_projectedResidue {x : EndAlgebra K I} (hx : x ∈ residual K I)
    (ha : q x ≠ 0) (hb : q (reverseMap K x) ≠ 0)
    (hd : Disjoint (carrier K cl L S hb) (opposite K cl L S ha)) :
    D.realize (reverseMap K x) ∈ LinearMap.range (SingularSupports.projectedResidue _
      (carrier_closed K cl L S hb) (opposite_closed K cl L S ha) hd k) := by
  rw [← SingularSupports.inf_range_forget_eq_range_projectedResidue]
  refine ⟨D.supported _ (reverse_mem_residual K hx) hb, ?_⟩
  rw [D.reverse x hx]
  exact swap_supported (D.supported x hx ha)

/-- Only the projected part of the residue needs to transfer into the
cycle image. The condition is restricted to the indicated pairs. -/
def AlgebraicResidues : Prop :=
  ∀ x ∈ residual K I, ∀ (ha : q x ≠ 0) (hb : q (reverseMap K x) ≠ 0)
    (hd : Disjoint (carrier K cl L S hb) (opposite K cl L S ha)),
    LinearMap.range (D.transfer.comp (SingularSupports.projectedResidue _
      (carrier_closed K cl L S hb) (opposite_closed K cl L S ha) hd k)) ≤ LinearMap.range cl

theorem nonalgebraic_residue_of_separation {x : EndAlgebra K I} (hx : x ∈ residual K I)
    (ha : q x ≠ 0) (hb : q (reverseMap K x) ≠ 0)
    (hd : Disjoint (carrier K cl L S hb) (opposite K cl L S ha)) :
    ∃ b, D.transfer (SingularSupports.projectedResidue _
      (carrier_closed K cl L S hb) (opposite_closed K cl L S ha) hd k b) ∉ LinearMap.range cl := by
  obtain ⟨b,hb'⟩ := separated_is_projectedResidue K cl L S D hx ha hb hd
  refine ⟨b,?_⟩
  rw [hb']
  intro h
  have he := (LinearMap.range cl).add_mem (D.compare _ (reverse_mem_residual K hx)) h
  rw [sub_add_cancel] at he
  exact hb ((obstruction_eq_zero_iff K cl L _).mpr he)

/-- Intersection now follows from transfer of the projected residues.
The toric test scheme need not be irreducible at this stage. -/
theorem meetsTranspose_of_algebraicResidues (hp : AlgebraicResidues K cl L S D) :
    MeetsTranspose K cl L S := by
  intro x hx ha hb hd
  have hd' : Disjoint (carrier K cl L S hb) (opposite K cl L S ha) := by
    exact Set.disjoint_left.mpr fun _ hu hv ↦ Set.disjoint_left.mp hd hu hv
  obtain ⟨b,hb'⟩ := nonalgebraic_residue_of_separation K cl L S D hx ha hb hd'
  exact hb' (hp x hx ha hb hd' ⟨b,rfl⟩)

/-- A topological sufficient condition for the transfer test. -/
theorem algebraicResidues_of_complement_vanishing
    (h : ∀ x ∈ residual K I, ∀ (ha : q x ≠ 0) (hb : q (reverseMap K x) ≠ 0),
      Disjoint (carrier K cl L S hb) (opposite K cl L S ha) →
      Subsingleton (SingularCochains.Cohomology
        (TopCat.of ↥((carrier K cl L S hb ∪ opposite K cl L S ha)ᶜ)) k)) :
    AlgebraicResidues K cl L S D := by
  rintro x hx ha hb hd _ ⟨b,rfl⟩
  rw [(h x hx ha hb hd).elim b 0, map_zero]
  exact (LinearMap.range cl).zero_mem

/-- With coverage, the target subspace is algebraic under this residue test. -/
theorem le_range_of_algebraicResidues [IrreducibleSpace Y] {E : Submodule ℚ H}
    (hc : Covers K cl L E) (hp : AlgebraicResidues K cl L S D) :
    E ≤ LinearMap.range cl :=
  le_range_of_vanishing K cl L E hc
    (vanishes_of_transpose K cl L S (meetsTranspose_of_algebraicResidues K cl L S D hp))

end HodgeConjecture.ToricSupportedComparison
