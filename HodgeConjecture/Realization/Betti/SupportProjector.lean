module

public import HodgeConjecture.LinearAlgebra.ProjectorDescent
public import HodgeConjecture.Realization.Betti.DisjointSupportResidue

/-!
# The comparison square for forgetting disjoint supports

Selecting one closed support defines a projector on relative cohomology.
Its ambiguity in absolute cohomology is exactly the projected residue
image. The quotient by this image admits the comparison square on the
part reached by supported classes, with no smoothness hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.SingularSupports

open ProjectorDescent

variable (X : Type) [TopologicalSpace X] {A B : Set X}
  (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B)

/-- Select the A component of a class with support in the union. -/
def leftProjector (m : ℕ) : Module.End ℚ (Supported X (A ∪ B) m) :=
  (extension X Set.subset_union_left m).comp ((LinearMap.fst ℚ _ _).comp
    (disjointSupportEquiv X hA hB hd m).symm.toLinearMap)

theorem leftProjector_apply (m : ℕ) (z : Supported X A m × Supported X B m) :
    leftProjector X hA hB hd m (disjointSupportEquiv X hA hB hd m z) =
      disjointSupportEquiv X hA hB hd m (z.1, 0) := by
  let d := disjointSupportEquiv X hA hB hd m
  change extension X Set.subset_union_left m (d.symm (d z)).1 =
    extension X Set.subset_union_left m z.1 + extension X Set.subset_union_right m 0
  rw [d.symm_apply_apply, map_zero, add_zero]

theorem leftProjector_idempotent (m : ℕ) :
    IsIdempotentElem (leftProjector X hA hB hd m) := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := (disjointSupportEquiv X hA hB hd m).surjective x
  rw [Module.End.mul_apply, leftProjector_apply, leftProjector_apply]

variable (k : ℕ)

local notation "f" => forget X (A ∪ B) (k + 1)
local notation "e" => leftProjector X hA hB hd (k + 1)
local notation "J" => LinearMap.range (projectedResidue X hA hB hd k)

theorem forget_projector_residue (b : SingularCochains.Cohomology
    (TopCat.of ↥((A ∪ B)ᶜ)) k) :
    f (e (residue X (A ∪ B) k b)) = projectedResidue X hA hB hd k b :=
  LinearMap.congr_fun (extension_forget X Set.subset_union_left (k + 1))
    (residueOnLeft X hA hB hd k b)

/-- This subspace also equals the intersection of the two absolute
support images by inf_range_forget_eq_range_projectedResidue. -/
theorem ambiguity_eq_range_projectedResidue : ambiguity f e = J := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨b, rfl⟩ := (exists_residue_iff X (A ∪ B) k x).mpr (LinearMap.mem_ker.mp hx)
    exact ⟨b, (forget_projector_residue X hA hB hd k b).symm⟩
  · rintro _ ⟨b, rfl⟩
    exact ⟨_, LinearMap.mem_ker.mpr ((exists_residue_iff X (A ∪ B) k _).mp ⟨b, rfl⟩),
      forget_projector_residue X hA hB hd k b⟩

/-- The smallest quotient loss that permits a projector square. -/
theorem projectedResidue_square :
    ∃! p : Module.End ℚ (LinearMap.range ((J).mkQ.comp f)), IsIdempotentElem p ∧
      p.comp ((J).mkQ.comp f).rangeRestrict = ((J).mkQ.comp f).rangeRestrict.comp e := by
  rw [← ambiguity_eq_range_projectedResidue]
  exact reduced_square f e (leftProjector_idempotent X hA hB hd _)

variable {N : Type*} [AddCommGroup N] [Module ℚ N]
  (T : SingularCochains.Cohomology (space X) (k + 1) →ₗ[ℚ] N)

theorem projectedResidue_le_ker_of_square
    (p : Module.End ℚ (LinearMap.range (T.comp f)))
    (hp : p.comp (T.comp f).rangeRestrict = (T.comp f).rangeRestrict.comp e) :
    J ≤ LinearMap.ker T := by
  rw [← ambiguity_eq_range_projectedResidue]
  exact le_ker_of_square f e T p hp

/-- Test a projected reading on the original absolute image. The target of
the reading need not carry a projector. -/
theorem projectedResidue_le_ker_iff :
    J ≤ LinearMap.ker T ↔
      ∃! g : LinearMap.range f →ₗ[ℚ] N, g.comp (f).rangeRestrict = T.comp ((f).comp e) := by
  rw [← ambiguity_eq_range_projectedResidue]
  exact le_ker_iff f e T

variable {Z H : Type*} [AddCommGroup Z] [Module ℚ Z] [AddCommGroup H] [Module ℚ H]
  (cl : Z →ₗ[ℚ] H) (P : SingularCochains.Cohomology (space X) (k + 1) →ₗ[ℚ] H)

/-- Reading the first support after transfer modulo the cycle image
depends only on the absolute class. -/
def ReadsLeft : Prop :=
  ∃! g : LinearMap.range f →ₗ[ℚ] H ⧸ LinearMap.range cl,
    g.comp (f).rangeRestrict = ((LinearMap.range cl).mkQ.comp P).comp ((f).comp e)

theorem readsLeft_iff :
    ReadsLeft X hA hB hd k cl P ↔
      LinearMap.range (P.comp (projectedResidue X hA hB hd k)) ≤ LinearMap.range cl := by
  unfold ReadsLeft
  rw [← projectedResidue_le_ker_iff, LinearMap.range_comp, Submodule.map_le_iff_le_comap,
    LinearMap.ker_comp, Submodule.ker_mkQ]

end HodgeConjecture.SingularSupports
