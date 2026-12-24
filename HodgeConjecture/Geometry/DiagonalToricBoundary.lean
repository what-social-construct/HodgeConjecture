module

public import HodgeConjecture.Geometry.DiagonalToric
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Support on the boundary of the diagonal toric model

Every point has nonempty rectangular support. Outside the diagonal chart,
the set of sources and the set of targets are disjoint. In particular
there is no composable pair of supported arrows there.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.ProjectiveToric

open AlgebraicGeometry

universe u

variable {B I : Type u} (a : B → I → ℤ) (k : Type u) [Field k]

/-- The degree-one generators give a projective open cover. -/
theorem exists_coordinate (x : model a k) :
    ∃ b : B, x ∈ Proj.basicOpen (grading a k) (coordinate a k b) := by
  let _ : IsScalarTower k (grading a k 0) (CoordinateRing a k) :=
    IsScalarTower.of_algebraMap_eq (R := k) (S := ↥(grading a k 0))
      (A := CoordinateRing a k) fun _ ↦ rfl
  have ht : Algebra.adjoin k (Set.range (coordinate a k)) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact top_unique fun y _ ↦ coordinates_surjective a k y
  have had : Algebra.adjoin (grading a k 0) (Set.range (coordinate a k)) = ⊤ := by
    rw [← Algebra.adjoin_adjoin_of_tower (R := k), ht]
    exact Algebra.adjoin_univ _ _
  have h := Proj.iSup_basicOpen_eq_top' (grading a k) (coordinate a k)
    (fun b ↦ ⟨1, coordinate_mem a k b⟩) had
  have hx : x ∈ ⨆ b, Proj.basicOpen (grading a k) (coordinate a k b) := h.ge (Set.mem_univ x)
  exact TopologicalSpace.Opens.mem_iSup.mp hx

end HodgeConjecture.ProjectiveToric

namespace HodgeConjecture.DiagonalToric

open AlgebraicGeometry DiagonalWeights

universe u

variable (k : Type u) [Field k] {I : Type u} [DecidableEq I]

/-- Nonvanishing at an arbitrary scheme point. -/
def supported (x : variety k I) (i j : I) : Prop :=
  x ∈ Proj.basicOpen (grades k I) (entry k i j)

def sources (x : variety k I) : Set I := {i | ∃ j, supported k x i j}

def targets (x : variety k I) : Set I := {j | ∃ i, supported k x i j}

theorem exists_supported (x : variety k I) : ∃ i j, supported k x i j := by
  obtain ⟨⟨i,j⟩, h⟩ := ProjectiveToric.exists_coordinate weight k x
  exact ⟨i,j,h⟩

theorem support_rectangular (x : variety k I) (i j : I) :
    supported k x i j ↔ i ∈ sources k x ∧ j ∈ targets k x := by
  refine ⟨fun h ↦ ⟨⟨j,h⟩,⟨i,h⟩⟩, ?_⟩
  rintro ⟨⟨m,him⟩,⟨l,hlj⟩⟩
  have h := Proj.basicOpen_mul (grades k I) (entry k i m) (entry k l j)
  rw [rectangle, Proj.basicOpen_mul] at h
  have hx : x ∈ Proj.basicOpen (grades k I) (entry k i m) ⊓
      Proj.basicOpen (grades k I) (entry k l j) := ⟨him,hlj⟩
  rw [← h] at hx
  exact hx.1

theorem boundary_iff_disjoint (b : I) (x : variety k I) :
    x ∉ Proj.basicOpen (grades k I) (entry k b b) ↔ Disjoint (sources k x) (targets k x) := by
  rw [Set.disjoint_left]
  constructor
  · intro hx i hi hj
    apply hx
    rw [diagonal_eq k b i]
    exact (support_rectangular k x i i).mpr ⟨hi,hj⟩
  · intro hd h
    exact hd (a := b) ⟨b,h⟩ ⟨b,h⟩

theorem no_composable_pair {b : I} {x : variety k I}
    (hx : x ∉ Proj.basicOpen (grades k I) (entry k b b)) {i j l : I}
    (hij : supported k x i j) (hjl : supported k x j l) : False := by
  have hd := Set.disjoint_left.mp ((boundary_iff_disjoint k b x).mp hx)
  exact hd (a := j) ⟨l,hjl⟩ ⟨i,hij⟩

end HodgeConjecture.DiagonalToric

end
