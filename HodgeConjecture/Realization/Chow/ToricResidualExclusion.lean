module

public import HodgeConjecture.Geometry.DiagonalFixedLocus
public import HodgeConjecture.Realization.Chow.SplitResidualObstruction

/-!
# Localization of a surviving ordered edge

Flipping its source negates an edge. A sign-independent assignment of
toric data to nonzero quotient classes that respects the flip therefore
gives a translation-fixed morphism. Its points must be on the boundary,
where two composable coordinates cannot both be supported. This tests a
proposed geometric assignment. No such assignment is postulated globally.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ToricResidualExclusion

open AlgebraicGeometry CategoryTheory ProjectiveToric DiagonalWeights DiagonalToric
open SplitChowCorrespondence SplitResidualProbes SplitDiagonalAction SplitResidualObstruction

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The sign change at i evaluated on the sum-zero character lattice. -/
def flipCharacter (i : I) : Multiplicative (DiagonalToric.Lattice I) →* ℚˣ where
  toFun m := (-1 : ℚˣ) ^ (m.toAdd.val i)
  map_one' := by
    change (-1 : ℚˣ) ^ (0 : ℤ) = 1
    rw [zpow_zero]
  map_mul' x y := by
    change (-1 : ℚˣ) ^ (x.toAdd.val i + y.toAdd.val i) = _
    rw [zpow_add]

omit [Fintype I] in
theorem flipCharacter_ne_one {i j : I} (hij : i ≠ j) : flipCharacter i ≠ 1 := by
  let m : DiagonalToric.Lattice I := ⟨weight (j,i), Submodule.subset_span (Set.mem_range_self _)⟩
  intro h
  have hm := DFunLike.congr_fun h (Multiplicative.ofAdd m)
  change (-1 : ℚˣ) ^ (weight (j,i) i) = 1 at hm
  have hweight : weight (j,i) i = 1 := by simp [weight, hij]
  rw [hweight, zpow_one] at hm
  exact (by decide : (-1 : ℚˣ) ≠ 1) hm

abbrev flipAction (i : I) : variety ℚ I ⟶ variety ℚ I :=
  MonomialAction.act (degree weight) ((flipCharacter i).comp (exponent I).toMultiplicative)

variable (K : Type) [Field K] {Z H : Type*} [AddCommGroup Z] [Module ℚ Z]
  [AddCommGroup H] [Module ℚ H] (cl : Z →ₗ[ℚ] H) (L : EndAlgebra K I →ₗ[ℚ] H)
  {Y : Scheme.{0}}

local notation "q" => obstruction K cl L

theorem flip_edge {i j : I} (hij : i ≠ j) :
    q (conjugate K (SplitDiagonalAction.flip i) (edge K i j)) = -q (edge K i j) := by
  rw [conjugate_edge]
  simp [SplitDiagonalAction.flip, Ne.symm hij]

/-- The data required on the nonzero locus only. In particular we never
ask for a fixed image of the zero vector. The flip law is imposed only
when both images are defined. -/
structure Support (Y : Scheme.{0}) where
  point : ∀ a : H ⧸ LinearMap.range cl, a ≠ 0 → (Y ⟶ variety ℚ I)
  neg : ∀ a ha, point (-a) (neg_ne_zero.mpr ha) = point a ha
  equivariant : ∀ i x (_hx : x ∈ residual K I) (ha : q x ≠ 0)
      (hb : q (conjugate K (SplitDiagonalAction.flip i) x) ≠ 0),
    point (q x) ha ≫ flipAction i = point (q (conjugate K (SplitDiagonalAction.flip i) x)) hb

variable (S : Support K cl L Y)

theorem edge_fixed {i j : I} (hij : i ≠ j) (ha : q (edge K i j) ≠ 0) :
    S.point _ ha ≫ flipAction i = S.point _ ha := by
  have hb : q (conjugate K (SplitDiagonalAction.flip i) (edge K i j)) ≠ 0 := by
    rw [flip_edge K cl L hij]
    exact neg_ne_zero.mpr ha
  have same : ∀ b (h : b ≠ 0), b = -q (edge K i j) → S.point b h = S.point _ ha := by
    rintro _ _ rfl
    exact S.neg _ ha
  exact (S.equivariant i _ (edge_mem_residual K hij) ha hb).trans
    (same _ hb (flip_edge K cl L hij))

theorem edge_on_boundary {i j : I} (hij : i ≠ j) (ha : q (edge K i j) ≠ 0)
    (y : Y) : S.point _ ha y ∉ Proj.basicOpen (grades ℚ I) (entry ℚ i i) :=
  not_mem_chart_of_translation_fixed ℚ i (flipCharacter i) (flipCharacter_ne_one hij) (S.point _ ha)
    (edge_fixed K cl L S hij ha) y

/-- A single composable pair at a single point suffices. In particular
the two orientations of a single edge suffice. -/
theorem vanishes_of_composable
    (h : ∀ i j : I, i ≠ j → ∀ ha : q (edge K i j) ≠ 0,
      ∃ (y : Y) (a b c : I), supported ℚ (S.point _ ha y) a b ∧
        supported ℚ (S.point _ ha y) b c) :
    Vanishes K cl L := by
  intro i j hij
  by_contra ha
  obtain ⟨y,_,_,_,hab,hbc⟩ := h i j hij ha
  exact no_composable_pair ℚ (edge_on_boundary K cl L S hij ha y) hab hbc

/-- It is enough that one ordered pair orbit occurs at one point and
the first label can be carried to the second. Global transitivity and
fixedness under all relabelings are unnecessary. -/
theorem vanishes_of_orbit {G : Type*} [Group G] (ρ : G →* Equiv.Perm I)
    (h : ∀ i j : I, i ≠ j → ∀ ha : q (edge K i j) ≠ 0,
      ∃ (y : Y) (a b : I), (∃ g, ρ g a = b) ∧
        ∀ g, supported ℚ (S.point _ ha y) (ρ g a) (ρ g b)) :
    Vanishes K cl L := by
  intro i j hij
  by_contra ha
  obtain ⟨y,_,_,hab,horbit⟩ := h i j hij ha
  exact boundary_orbit_separates ℚ ρ (edge_on_boundary K cl L S hij ha y) horbit hab

end HodgeConjecture.ToricResidualExclusion
