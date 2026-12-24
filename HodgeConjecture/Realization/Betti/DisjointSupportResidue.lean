module

public import HodgeConjecture.Realization.Betti.DisjointSupportDetection
public import HodgeConjecture.Realization.Betti.Residue

/-!
# Absolute classes carried by two disjoint closed supports

Relative cohomology on a disjoint union splits. Forgetting support can
identify absolute classes from the two pieces. Their common image is
exactly the image of the complement residue projected to the first
piece and then forgotten.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.SingularSupports

variable (X : Type) [TopologicalSpace X] {A B : Set X}
  (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B)

/-- Add the two extensions to the union. -/
def disjointSupportEquiv (m : ℕ) :
    (Supported X A m × Supported X B m) ≃ₗ[ℚ] Supported X (A ∪ B) m :=
  LinearEquiv.ofBijective _ (coprod_extension_bijective X hA hB hd
    Set.subset_union_left Set.subset_union_right rfl m)

theorem forget_disjointSupportEquiv (m : ℕ) (z : Supported X A m × Supported X B m) :
    forget X (A ∪ B) m (disjointSupportEquiv X hA hB hd m z) =
      forget X A m z.1 + forget X B m z.2 := by
  change forget X (A ∪ B) m (extension X Set.subset_union_left m z.1 +
    extension X Set.subset_union_right m z.2) = _
  rw [map_add, ← LinearMap.comp_apply, extension_forget,
    ← LinearMap.comp_apply, extension_forget]

variable (k : ℕ)

/-- First component of the relative boundary of a class on the complement. -/
def residueOnLeft :
    SingularCochains.Cohomology (TopCat.of ↥((A ∪ B)ᶜ)) k →ₗ[ℚ] Supported X A (k + 1) :=
  (LinearMap.fst ℚ _ _).comp
    ((disjointSupportEquiv X hA hB hd (k + 1)).symm.toLinearMap.comp (residue X (A ∪ B) k))

/-- Absolute realization of the first component of the relative boundary. -/
def projectedResidue :
    SingularCochains.Cohomology (TopCat.of ↥((A ∪ B)ᶜ)) k →ₗ[ℚ]
      SingularCochains.Cohomology (space X) (k + 1) :=
  (forget X A (k + 1)).comp (residueOnLeft X hA hB hd k)

theorem inf_range_forget_eq_range_projectedResidue :
    LinearMap.range (forget X A (k + 1)) ⊓ LinearMap.range (forget X B (k + 1)) =
      LinearMap.range (projectedResidue X hA hB hd k) := by
  let e := disjointSupportEquiv X hA hB hd (k + 1)
  have he : ∀ z, forget X (A ∪ B) (k + 1) (e z) =
      forget X A (k + 1) z.1 + forget X B (k + 1) z.2 :=
    forget_disjointSupportEquiv X hA hB hd (k + 1)
  ext α
  constructor
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    have hz : forget X (A ∪ B) (k + 1) (e (u, -v)) = 0 := by
      rw [he]
      exact (congrArg₂ (· + ·) hu ((map_neg _ _).trans (congrArg Neg.neg hv))).trans
        (add_neg_cancel α)
    obtain ⟨b,hb⟩ := (exists_residue_iff X (A ∪ B) k _).mpr hz
    refine ⟨b,?_⟩
    change forget X A (k + 1) (e.symm (residue X (A ∪ B) k b)).1 = α
    rw [hb, e.symm_apply_apply]
    exact hu
  · rintro ⟨b,rfl⟩
    let z := e.symm (residue X (A ∪ B) k b)
    have hz := (exists_residue_iff X (A ∪ B) k (e z)).mp ⟨b,(e.apply_symm_apply _).symm⟩
    rw [he] at hz
    refine ⟨⟨z.1,rfl⟩,⟨-z.2,?_⟩⟩
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left hz).symm

variable {α : SingularCochains.Cohomology (space X) (k + 1)}

/-- It suffices to represent projected residues, even when the full
supported groups contain classes outside the cycle image. -/
theorem common_mem_range_of_projectedResidue {Z : Type*} [AddCommGroup Z] [Module ℚ Z]
    (cl : Z →ₗ[ℚ] SingularCochains.Cohomology (space X) (k + 1))
    (hp : LinearMap.range (projectedResidue X hA hB hd k) ≤ LinearMap.range cl)
    (ha : α ∈ LinearMap.range (forget X A (k + 1)))
    (hb : α ∈ LinearMap.range (forget X B (k + 1))) :
    α ∈ LinearMap.range cl := by
  apply hp
  rw [← inf_range_forget_eq_range_projectedResidue]
  exact ⟨ha,hb⟩

include hA hB hd in
theorem common_eq_zero_of_complement_vanishing
    (h0 : Subsingleton (SingularCochains.Cohomology (TopCat.of ↥((A ∪ B)ᶜ)) k))
    (ha : α ∈ LinearMap.range (forget X A (k + 1)))
    (hb : α ∈ LinearMap.range (forget X B (k + 1))) :
    α = 0 := by
  have h : α ∈ LinearMap.range (projectedResidue X hA hB hd k) := by
    rw [← inf_range_forget_eq_range_projectedResidue]
    exact ⟨ha,hb⟩
  obtain ⟨b,rfl⟩ := h
  rw [h0.elim b 0, map_zero]

end HodgeConjecture.SingularSupports
