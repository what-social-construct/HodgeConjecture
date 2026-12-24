module

public import HodgeConjecture.Geometry.DiagonalTranspose
public import HodgeConjecture.Realization.Chow.Examples.SplitTranspose
public import HodgeConjecture.Realization.Chow.ToricResidualExclusion

/-!
# Using both transpose eigenspaces to exclude a surviving edge

The transpose of one edge is usually a different edge. Instead, test the
quadratic and cubic probes. Each is negated by a label flip, while
transposition preserves its line. When the reversed locus meets the transpose
of the original one, both probes vanish modulo algebraic classes.

All geometric requirements are local to a proposed support assignment.
No transpose on the cohomology quotient is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ToricResidualExclusion

open AlgebraicGeometry CategoryTheory DiagonalToric
open SplitChowCorrespondence SplitChowTranspose SplitResidualProbes
open SplitDiagonalAction SplitResidualObstruction

variable (K : Type) [Field K] {I : Type} [Fintype I] [DecidableEq I]
  {Z H : Type*} [AddCommGroup Z] [Module ℚ Z] [AddCommGroup H] [Module ℚ H]
  (cl : Z →ₗ[ℚ] H) (L : EndAlgebra K I →ₗ[ℚ] H)
  {Y : Scheme.{0}} (S : Support K cl L Y)

local notation "q" => obstruction K cl L

/-- The closed image of the test scheme for a nonzero obstruction. -/
def locus {a : H ⧸ LinearMap.range cl} (ha : a ≠ 0) : Set (variety ℚ I) :=
  closure (Set.range (S.point a ha))

/-- Only a single point of intersection is required for each pair
of surviving residuals related by transpose. -/
def MeetsTranspose : Prop :=
  ∀ x ∈ residual K I, ∀ (ha : q x ≠ 0) (hb : q (reverseMap K x) ≠ 0),
    ¬ Disjoint (locus K cl L S hb) (DiagonalToric.transpose ℚ '' locus K cl L S ha)

/-- One way to obtain the intersection is to realize reversal by a
change of parameter. The change may depend on the correspondence. -/
theorem meetsTranspose_of_reparametrization [Nonempty Y]
    (ht : ∀ x ∈ residual K I, ∀ (ha : q x ≠ 0) (hb : q (reverseMap K x) ≠ 0),
      ∃ r : Y ⟶ Y, S.point _ ha ≫ DiagonalToric.transpose ℚ = r ≫ S.point _ hb) :
    MeetsTranspose K cl L S := by
  intro x hx ha hb hd
  obtain ⟨r,hr⟩ := ht x hx ha hb
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  have hy : DiagonalToric.transpose ℚ (S.point _ ha y) = S.point _ hb (r y) :=
    congrArg (fun f : Y ⟶ variety ℚ I ↦ f y) hr
  have hdis := Set.disjoint_left.mp hd
  exact hdis (a := S.point _ hb (r y))
    (subset_closure (Set.mem_range_self _))
    ⟨S.point _ ha y,subset_closure (Set.mem_range_self _),hy⟩

private theorem point_eq_of_sign {a b : H ⧸ LinearMap.range cl} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : b = a ∨ b = -a) : S.point _ hb = S.point _ ha := by
  rcases h with rfl | rfl
  · rfl
  · exact S.neg _ ha

theorem flip_reverse_edge {i j : I} (hij : i ≠ j) :
    q (conjugate K (SplitDiagonalAction.flip i) (edge K j i)) = -q (edge K j i) := by
  rw [conjugate_edge]
  simp [SplitDiagonalAction.flip, Ne.symm hij]

variable [IrreducibleSpace Y]

/-- This necessary condition for a surviving probe uses no hypothesis
relating the two transposes. -/
theorem probe_disjoint {i j : I} (hij : i ≠ j) {x : EndAlgebra K I}
    (hx : x ∈ residual K I) (hf : q (conjugate K (SplitDiagonalAction.flip i) x) = -q x)
    (ha : q x ≠ 0) :
    Disjoint (locus K cl L S ha) (DiagonalToric.transpose ℚ '' locus K cl L S ha) := by
  have hb : q (conjugate K (SplitDiagonalAction.flip i) x) ≠ 0 := by
    rw [hf]
    exact neg_ne_zero.mpr ha
  have hact : S.point _ ha ≫ flipAction i = S.point _ ha :=
    (S.equivariant i x hx ha hb).trans (point_eq_of_sign K cl L S ha hb (.inr hf))
  exact disjoint_transpose_of_translation_fixed ℚ i (flipCharacter i)
    (flipCharacter_ne_one hij) (S.point _ ha) hact

/-- The transpose fixes the probe up to sign. Thus the intersection
would have to occur between its own closed image and the transpose. -/
theorem probe_vanishes (ht : MeetsTranspose K cl L S)
    {i j : I} (hij : i ≠ j) {x : EndAlgebra K I} (hx : x ∈ residual K I)
    (hf : q (conjugate K (SplitDiagonalAction.flip i) x) = -q x)
    (hr : reverseMap K x = x ∨ reverseMap K x = -x) :
    q x = 0 := by
  by_contra ha
  have hs : q (reverseMap K x) = q x ∨ q (reverseMap K x) = -q x := by
    rcases hr with h | h
    · exact .inl (congrArg q h)
    · exact .inr ((congrArg q h).trans (map_neg q x))
  have hc : q (reverseMap K x) ≠ 0 := by
    rcases hs with h | h
    · rwa [h]
    · rw [h]
      exact neg_ne_zero.mpr ha
  apply ht x hx ha hc
  unfold locus
  rw [point_eq_of_sign K cl L S ha hc hs]
  exact probe_disjoint K cl L S hij hx hf ha

theorem quadratic_vanishes (ht : MeetsTranspose K cl L S) {i j : I} (hij : i ≠ j) :
    q (quadratic K i j) = 0 := by
  refine probe_vanishes K cl L S ht hij ?_ ?_ (.inl (reverse_quadratic K hij))
  · rw [quadratic_eq K hij]
    exact (residual K I).neg_mem ((residual K I).add_mem
      (edge_mem_residual K hij) (edge_mem_residual K hij.symm))
  · rw [quadratic_eq K hij, map_neg, map_add, map_neg, map_add, flip_edge K cl L hij,
      flip_reverse_edge K cl L hij, map_neg, map_add, neg_add]
    simp only [neg_neg]

theorem cubic_vanishes (ht : MeetsTranspose K cl L S) {i j : I} (hij : i ≠ j) :
    q (cubic K i j) = 0 := by
  refine probe_vanishes K cl L S ht hij ?_ ?_ (.inr (reverse_cubic K hij))
  · rw [cubic_eq K hij]
    exact (residual K I).sub_mem (edge_mem_residual K hij.symm) (edge_mem_residual K hij)
  · rw [cubic_eq K hij, map_sub, map_sub, flip_reverse_edge K cl L hij, flip_edge K cl L hij,
      map_sub, neg_sub, neg_sub_neg]

/-- Reconstructing the ordered edge requires both signs. -/
theorem vanishes_of_transpose (ht : MeetsTranspose K cl L S) : Vanishes K cl L := by
  intro i j hij
  rw [edge_reconstruction K hij, map_smul, map_add, quadratic_vanishes K cl L S ht hij,
    cubic_vanishes K cl L S ht hij, add_zero, smul_zero]

/-- For a given assignment with irreducible source, proving intersection
on surviving residuals carries exactly the vanishing obligation. -/
theorem meetsTranspose_iff_vanishes :
    MeetsTranspose K cl L S ↔ Vanishes K cl L := by
  refine ⟨vanishes_of_transpose K cl L S, fun hv x hx ha ↦ ?_⟩
  exact (ha ((vanishes_on_residual_iff_edges K q).mpr hv x hx)).elim

end HodgeConjecture.ToricResidualExclusion
