module

public import HodgeConjecture.Realization.Betti.DisjointSupportDetection

@[expose] public section

/-!
# Separating components of a supported class

Remove an exceptional set C, then remove all surviving components
other than the one being tested. The tests kill every off-diagonal
extension. They are jointly injective if the components separate off C
and the degree-m group with support in C vanishes.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.SingularSupports

open SingularSubcomplexes

variable (X : Type) [TopologicalSpace X] {ι : Type*} (A : ι → Set X) (C : Set X)

omit [TopologicalSpace X] in
theorem remaining_union :
    remaining X (⋃ j, A j) C = ⋃ j, remaining X (A j) C :=
  Set.preimage_iUnion

/-- First restriction, retaining the union of all the remaining pieces. -/
def separate (m : ℕ) : Supported X (⋃ j, A j) m →ₗ[ℚ]
    Supported ↥(Cᶜ) (⋃ j, remaining X (A j) C) m :=
  SingularSupportsPullback.pullback (subsetInclusion (space X) Cᶜ)
    (remaining_union X A C).le m

/-- Restrict first away from C, then away from all the other components. -/
def piece (m : ℕ) (i : ι) :=
  (remove ↥(Cᶜ) (⋃ j, remaining X (A j) C)
    (⋃ j, ⋃ _ : j ≠ i, remaining X (A j) C) m).comp (separate X A C m)

theorem piece_extension_ne (m : ℕ) (i j : ι) (hne : j ≠ i) (z : Supported X (A j) m) :
    piece X A C m i (extension X (Set.subset_iUnion A j) m z) = 0 := by
  let B := fun l ↦ remaining X (A l) C
  let G := ⋃ l, ⋃ _ : l ≠ i, B l
  have hj : B j ⊆ G := Set.subset_iUnion_of_subset j (Set.subset_iUnion (fun _ : j ≠ i ↦ B j) hne)
  have hg : G ⊆ ⋃ l, B l :=
    Set.iUnion_subset fun l ↦ Set.iUnion_subset fun _ ↦ Set.subset_iUnion B l
  change remove _ _ G m (separate X A C m (extension X (Set.subset_iUnion A j) m z)) = 0
  rw [← LinearMap.mem_ker, ← range_extension_eq_ker_remove _ _ _ hg]
  let t := remove X (A j) C m z
  refine ⟨extension _ hj m t, ?_⟩
  refine (LinearMap.congr_fun (extension_trans _ hj hg m) t).trans ?_
  exact (LinearMap.congr_fun (SingularSupportsPullback.extension_naturality
    (subsetInclusion (space X) Cᶜ) (hj.trans hg) (Set.subset_iUnion A j)
      (Set.Subset.rfl : B j ⊆ B j) (remaining_union X A C).le m) z).symm

theorem eq_of_piece_eq [Fintype ι] (hc : ∀ j, IsClosed (A j)) (hs : C ⊆ ⋃ j, A j)
    (hd : Pairwise (fun i j ↦ Disjoint (remaining X (A i) C) (remaining X (A j) C)))
    (m : ℕ) (hm : Subsingleton (Supported X C m)) (z w : Supported X (⋃ j, A j) m)
    (h : ∀ i, piece X A C m i z = piece X A C m i w) : z = w := by
  have he : separate X A C m =
      (equalityEquiv _ (remaining_union X A C) m).toLinearMap.comp (remove X (⋃ j, A j) C m) := by
    rw [equalityEquiv_toLinearMap]
    have hh := SingularSupportsPullback.extension_naturality
      (subsetInclusion (space X) Cᶜ) (remaining_union X A C).le
      (Set.Subset.rfl : (⋃ j, A j) ⊆ ⋃ j, A j)
      (Set.Subset.rfl : remaining X (⋃ j, A j) C ⊆ remaining X (⋃ j, A j) C)
      (remaining_union X A C).le m
    rw [extension_self, LinearMap.comp_id] at hh
    exact hh
  have hi : Function.Injective (separate X A C m) := by
    rw [he]
    exact (LinearEquiv.injective _).comp (remove_injective X _ C hs m hm)
  apply hi
  exact eq_of_remove_eq _ (fun j ↦ remaining X (A j) C)
    (fun j ↦ (hc j).preimage continuous_subtype_val) hd m _ _ h

end HodgeConjecture.SingularSupports

end
