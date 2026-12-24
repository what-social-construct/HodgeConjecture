module

public import HodgeConjecture.Realization.ToricSupportProjector
import Mathlib.Tactic.Module

/-!
# What a missing transpose sign excludes

A missing positive sign excludes the quadratic probe modulo the cycle
image. A missing negative sign excludes the cubic probe. Each conclusion
alone relates the two ordered edges. The missing sign may also vary with
the locus, in which case the relation holds for proportional edge images.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ToricSupportedComparison

open AlgebraicGeometry DiagonalToric SplitChowCorrespondence SplitChowTranspose
open SplitResidualProbes SplitDiagonalAction SplitResidualObstruction ToricResidualExclusion

variable {I : Type} [DecidableEq I]

/-- The same family of opposite loci used in TransfersOpposites. -/
def OnOpposites (P : Set (variety ℚ I) → Prop) : Prop :=
  ∀ F, IsClosed F → IsIrreducible F → Disjoint F (DiagonalToric.transpose ℚ '' F) → P F

variable {Z H : Type*} [AddCommGroup Z] [Module ℚ Z] [AddCommGroup H] [Module ℚ H]
  (cl : Z →ₗ[ℚ] H) (K : Type) [Field K] [Fintype I] (L : EndAlgebra K I →ₗ[ℚ] H)
  {Y : Scheme.{0}} [IrreducibleSpace Y] (S : ToricResidualExclusion.Support K cl L Y)
  {k : ℕ} (D : Comparison K cl L S (k + 1))

local notation "q" => obstruction K cl L

theorem quadratic_zero_iff_edge_neg {i j : I} (hij : i ≠ j) :
    q (quadratic K i j) = 0 ↔ q (edge K j i) = -q (edge K i j) := by
  rw [quadratic_eq K hij, map_neg, map_add, neg_eq_zero]
  exact ⟨eq_neg_of_add_eq_zero_right, fun h ↦ by rw [h, add_neg_cancel]⟩

theorem cubic_zero_iff_edge_eq {i j : I} (hij : i ≠ j) :
    q (cubic K i j) = 0 ↔ q (edge K j i) = q (edge K i j) := by
  rw [cubic_eq K hij, map_sub, sub_eq_zero]

private theorem on_probe {P : Set (variety ℚ I) → Prop} (hp : OnOpposites P)
    {i j : I} (hij : i ≠ j) {x : EndAlgebra K I} (hx : x ∈ residual K I)
    (hf : q (conjugate K (SplitDiagonalAction.flip i) x) = -q x) (ha : q x ≠ 0) :
    P (locus K cl L S ha) := by
  refine hp _ isClosed_closure ?_ (probe_disjoint K cl L S hij hx hf ha)
  apply IsIrreducible.closure
  simpa only [Set.image_univ] using
    (IrreducibleSpace.isIrreducible_univ Y).image (S.point _ ha)
      (S.point _ ha).continuous.continuousOn

private theorem flip_quadratic {i j : I} (hij : i ≠ j) :
    q (conjugate K (SplitDiagonalAction.flip i) (quadratic K i j)) = -q (quadratic K i j) := by
  rw [quadratic_eq K hij, map_neg, map_add, map_neg, map_add, flip_edge K cl L hij,
    flip_reverse_edge K cl L hij, map_neg, map_add, neg_add]
  simp only [neg_neg]

omit [IrreducibleSpace Y] in
private theorem plus_of_survivor {x : EndAlgebra K I} (hx : x ∈ residual K I)
    (ha : q x ≠ 0) (hr : reverseMap K x = x) :
    D.realize x ∈ supportedPlus (locus K cl L S ha) (k + 1) :=
  ⟨D.supported x hx ha, (D.reverse x hx).symm.trans (congrArg D.realize hr)⟩

omit [IrreducibleSpace Y] in
private theorem minus_of_survivor {x : EndAlgebra K I} (hx : x ∈ residual K I)
    (ha : q x ≠ 0) (hr : reverseMap K x = -x) :
    D.realize x ∈ supportedMinus (locus K cl L S ha) (k + 1) :=
  ⟨D.supported x hx ha,
    (D.reverse x hx).symm.trans ((congrArg D.realize hr).trans (map_neg _ _))⟩

omit [IrreducibleSpace Y] in
private theorem realize_ne_zero {x : EndAlgebra K I} (hx : x ∈ residual K I)
    (ha : q x ≠ 0) : D.realize x ≠ 0 := by
  intro hz
  have h := D.compare x hx
  rw [hz, map_zero, sub_zero] at h
  exact ha ((obstruction_eq_zero_iff K cl L x).mpr h)

include D

theorem quadratic_vanishes_of_no_plus
    (hp : OnOpposites (I := I) fun F ↦ supportedPlus F (k + 1) = ⊥)
    {i j : I} (hij : i ≠ j) : q (quadratic K i j) = 0 := by
  by_contra ha
  have hx : quadratic K i j ∈ residual K I := meet_mem_residual K (probe_mem_residual K i) _
  have hz := on_probe cl K L S hp hij hx (flip_quadratic cl K L hij) ha
  have hm := plus_of_survivor cl K L S D hx ha (reverse_quadratic K hij)
  exact realize_ne_zero cl K L S D hx ha ((Submodule.mem_bot ℚ).mp (hz.le hm))

theorem cubic_vanishes_of_no_minus
    (hm : OnOpposites (I := I) fun F ↦ supportedMinus F (k + 1) = ⊥)
    {i j : I} (hij : i ≠ j) : q (cubic K i j) = 0 := by
  by_contra ha
  have hx : cubic K i j ∈ residual K I :=
    meet_mem_residual K (meet_mem_residual K (probe_mem_residual K i) _) _
  have hz := on_probe cl K L S hm hij hx (by
    rw [cubic_eq K hij, map_sub, map_sub, flip_reverse_edge K cl L hij, flip_edge K cl L hij,
      map_sub, neg_sub, neg_sub_neg]) ha
  have hu := minus_of_survivor cl K L S D hx ha (reverse_cubic K hij)
  exact realize_ne_zero cl K L S D hx ha ((Submodule.mem_bot ℚ).mp (hz.le hu))

theorem edge_neg_of_no_plus (hp : OnOpposites (I := I) fun F ↦ supportedPlus F (k + 1) = ⊥)
    {i j : I} (hij : i ≠ j) : q (edge K j i) = -q (edge K i j) :=
  (quadratic_zero_iff_edge_neg cl K L hij).mp (quadratic_vanishes_of_no_plus cl K L S D hp hij)

theorem edge_eq_of_no_minus (hm : OnOpposites (I := I) fun F ↦ supportedMinus F (k + 1) = ⊥)
    {i j : I} (hij : i ≠ j) : q (edge K j i) = q (edge K i j) :=
  (cubic_zero_iff_edge_eq cl K L hij).mp (cubic_vanishes_of_no_minus cl K L S D hm hij)

/-- If the missing sign can vary by locus, proportional edge readings still
have to agree up to sign. Otherwise suitable multiples of both signed probes
would survive at exactly the same quotient vector. -/
theorem edge_eq_or_neg_of_proportional
    (hd : OnOpposites (I := I) fun F ↦
      supportedPlus F (k + 1) = ⊥ ∨ supportedMinus F (k + 1) = ⊥)
    {i j : I} (hij : i ≠ j) {c : ℚ} (he : q (edge K j i) = c • q (edge K i j)) :
    q (edge K j i) = q (edge K i j) ∨ q (edge K j i) = -q (edge K i j) := by
  by_cases h : c = 1
  · exact .inl (by rw [he, h, one_smul])
  right
  apply (quadratic_zero_iff_edge_neg cl K L hij).mp
  by_contra hn
  let x := (1 - c) • quadratic K i j
  let y := (1 + c) • cubic K i j
  have hxq : quadratic K i j ∈ residual K I := meet_mem_residual K (probe_mem_residual K i) _
  have hx : x ∈ residual K I := Submodule.smul_mem _ _ hxq
  have hy : y ∈ residual K I := Submodule.smul_mem _ _ (meet_mem_residual K hxq _)
  have ha : q x ≠ 0 := by
    unfold x
    rw [map_smul]
    exact smul_ne_zero (sub_ne_zero.mpr (Ne.symm h)) hn
  have hab : q y = q x := by
    unfold x y
    rw [map_smul, map_smul, quadratic_eq K hij, cubic_eq K hij, map_sub, map_neg, map_add, he]
    module
  have hb : q y ≠ 0 := by rwa [hab]
  have hf : q (conjugate K (SplitDiagonalAction.flip i) x) = -q x := by
    unfold x
    simp only [map_smul, flip_quadratic cl K L hij, smul_neg]
  rcases on_probe cl K L S hd hij hx hf ha with hp | hm
  · have hu := plus_of_survivor cl K L S D hx ha (by
      unfold x
      rw [map_smul, reverse_quadratic K hij])
    exact realize_ne_zero cl K L S D hx ha ((Submodule.mem_bot ℚ).mp (hp.le hu))
  · have hv := minus_of_survivor cl K L S D hy hb (by
      unfold y
      rw [map_smul, reverse_cubic K hij, smul_neg])
    have hl : ∀ b (hb' : b ≠ 0), b = q x → locus K cl L S hb' = locus K cl L S ha := by
      rintro _ _ rfl
      rfl
    rw [hl _ hb hab] at hv
    exact realize_ne_zero cl K L S D hy hb ((Submodule.mem_bot ℚ).mp (hm.le hv))

end HodgeConjecture.ToricSupportedComparison
