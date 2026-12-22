module

public import HodgeConjecture.Realization.Betti.Residue
public import HodgeConjecture.Realization.Betti.ComponentRestriction

@[expose] public section

/-!
# Complement residues on individual components

Restrict a class on the complement of the full union to the complement
of one surviving piece. Naturality of the relative connecting map identifies
its boundary with the component test of the original residue.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.SingularSupports

open CategoryTheory SingularSubcomplexes

variable (X : Type) [TopologicalSpace X] {ι : Type*} (A : ι → Set X) (C : Set X) (i : ι)

/-- Remove the exceptional subset and then every other surviving component. -/
abbrev pieceSpace : Type := ↥((⋃ j, ⋃ _ : j ≠ i, remaining X (A j) C)ᶜ)

/-- The support of the component test in its own ambient space. -/
abbrev pieceSupport : Set (pieceSpace X A C i) :=
  remaining ↥(Cᶜ) (⋃ j, remaining X (A j) C)
    (⋃ j, ⋃ _ : j ≠ i, remaining X (A j) C)

theorem isClosed_pieceSupport [Fintype ι] (hc : ∀ j, IsClosed (A j)) :
    IsClosed (pieceSupport X A C i) :=
  (isClosed_iUnion_of_finite fun j ↦
    (hc j).preimage (continuous_subtype_val (p := fun x ↦ x ∈ Cᶜ))).preimage
      continuous_subtype_val

private def pieceInclusion : space (pieceSpace X A C i) ⟶ space X :=
  subsetInclusion (space ↥(Cᶜ)) (⋃ j, ⋃ _ : j ≠ i, remaining X (A j) C)ᶜ ≫
    subsetInclusion (space X) Cᶜ

private theorem piece_preimage :
    (pieceInclusion X A C i) ⁻¹' (⋃ j, A j) ⊆ pieceSupport X A C i :=
  SingularSupportsPullback.compCondition
    (f := subsetInclusion (space ↥(Cᶜ)) (⋃ j, ⋃ _ : j ≠ i, remaining X (A j) C)ᶜ)
    (g := subsetInclusion (space X) Cᶜ)
    (Set.Subset.rfl : pieceSupport X A C i ⊆ pieceSupport X A C i) (remaining_union X A C).le

/-- The actual inclusion of the complement in the test space into the
complement of the entire union in the original space. -/
def pieceComplementMap :
    TopCat.of ↥((pieceSupport X A C i)ᶜ) ⟶ TopCat.of ↥((⋃ j, A j)ᶜ) :=
  TopCat.ofHom ⟨fun x ↦ ⟨x.val.val.val,
    fun hx ↦ x.property ((remaining_union X A C).le (show
      x.val.val ∈ remaining X (⋃ j, A j) C from hx))⟩, by fun_prop⟩

/-- Each test of a global residue is the native residue of the same
complement class pulled back to the punctured piece. -/
theorem piece_residue (k : ℕ) (b : SingularCochains.Cohomology (TopCat.of ↥((⋃ j, A j)ᶜ)) k) :
    piece X A C (k + 1) i (residue X (⋃ j, A j) k b) =
      residue (pieceSpace X A C i) (pieceSupport X A C i) k
        (SingularCochains.cohomologyPullback (pieceComplementMap X A C i) k b) := by
  unfold piece remove separate
  rw [← SingularSupportsPullback.pullback_comp]
  exact congrArg (fun f ↦ f b) (RelativeCochains.connecting_subtype_naturality
    (pieceInclusion X A C i) (pieceSupport X A C i)ᶜ (⋃ j, A j)ᶜ
    (SingularSupportsPullback.complementCondition _ (piece_preimage X A C i))
    (pieceComplementMap X A C i) rfl k)

end HodgeConjecture.SingularSupports

end
