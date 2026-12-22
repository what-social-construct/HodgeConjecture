module

public import HodgeConjecture.Realization.Betti.SupportRemoval

@[expose] public section

/-!
# Detecting supported classes on a disjoint closed decomposition

A class vanishing after removal of every other piece comes from those
other pieces by exactness. Binary additivity then allows us to discard
one piece at a time until the support is empty. The pieces need only be
closed and pairwise disjoint, with no separation hypothesis on the space.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.SingularSupports

variable (X : Type) [TopologicalSpace X]

/-- The sum of support extensions is bijective for disjoint closed pieces. -/
theorem coprod_extension_bijective {A B F : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hd : Disjoint A B) (ha : A ⊆ F) (hb : B ⊆ F) (hu : F = A ∪ B) (m : ℕ) :
    Function.Bijective ((extension X ha m).coprod (extension X hb m)) := by
  have hcover : Aᶜ ∪ Bᶜ = Set.univ := by
    rw [← Set.compl_inter, Set.disjoint_iff_inter_eq_empty.mp hd, Set.compl_empty]
  have hC : boundary X F = SingularSubcomplexes.subsetSingular (space X) (Aᶜ ∩ Bᶜ) := by
    rw [hu, ← Set.compl_union]
  have hCA : boundary X F ≤ boundary X A := by
    simpa only [SSet.Subcomplex.preimage_id] using extensionCondition X ha
  have hCB : boundary X F ≤ boundary X B := by
    simpa only [SSet.Subcomplex.preimage_id] using extensionCondition X hb
  exact relativeBinary_bijective_of_eq X Aᶜ Bᶜ hA.isOpen_compl hB.isOpen_compl hcover
    (boundary X F) hC hCA hCB m

/-- In a decomposition F = A ∪ G, a class carried both by A ∪ B and by G
is already carried by B whenever B is closed in X and contained in G. -/
private theorem discard {A B G S F : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hG : IsClosed G) (hd : Disjoint A G) (hs : S = A ∪ B) (hf : F = A ∪ G)
    (hbg : B ⊆ G) (hsf : S ⊆ F) (hgf : G ⊆ F) (m : ℕ) (z : Supported X F m)
    (hzs : z ∈ LinearMap.range (extension X hsf m))
    (hzg : z ∈ LinearMap.range (extension X hgf m)) :
    z ∈ LinearMap.range (extension X (hbg.trans hgf) m) := by
  have has : A ⊆ S := hs.symm ▸ Set.subset_union_left
  have hbs : B ⊆ S := hs.symm ▸ Set.subset_union_right
  obtain ⟨x, hx⟩ := hzs
  obtain ⟨y, hy⟩ := hzg
  obtain ⟨⟨u, v⟩, huv⟩ := (coprod_extension_bijective X hA hB (hd.mono_right hbg)
    has hbs hs m).surjective x
  change extension X has m u + extension X hbs m v = x at huv
  have he : extension X (has.trans hsf) m u + extension X (hbg.trans hgf) m v = z := by
    rw [← hx, ← huv, map_add]
    exact congrArg₂ (· + ·) (LinearMap.congr_fun (extension_trans X has hsf m) u).symm
      (LinearMap.congr_fun (extension_trans X hbs hsf m) v).symm
  have hpair : (u, extension X hbg m v) = (0, y) := by
    apply (coprod_extension_bijective X hA hG hd (has.trans hsf) hgf hf m).injective
    change extension X (has.trans hsf) m u + extension X hgf m (extension X hbg m v) =
      extension X (has.trans hsf) m 0 + extension X hgf m y
    rw [map_zero, zero_add, hy, ← LinearMap.comp_apply, extension_trans, he]
  have hu : u = 0 := congrArg Prod.fst hpair
  exact ⟨v, by simpa only [hu, map_zero, zero_add] using he⟩

/-- Supported cohomology on a finite disjoint union of closed pieces is
detected by restriction to each open obtained by removing the other pieces. -/
theorem eq_of_remove_eq {ι : Type*} [Fintype ι] (A : ι → Set X) (hc : ∀ i, IsClosed (A i))
    (hd : Pairwise (fun i j ↦ Disjoint (A i) (A j))) (m : ℕ)
    (z w : Supported X (⋃ i, A i) m)
    (h : ∀ i, remove X (⋃ i, A i) (⋃ j, ⋃ _ : j ≠ i, A j) m z =
      remove X (⋃ i, A i) (⋃ j, ⋃ _ : j ≠ i, A j) m w) : z = w := by
  classical
  let F := ⋃ i, A i
  let G (i : ι) := ⋃ j, ⋃ _ : j ≠ i, A j
  have hg (i : ι) : G i ⊆ F :=
    Set.iUnion_subset fun j ↦ Set.iUnion_subset fun _ ↦ Set.subset_iUnion A j
  have hz (i : ι) : z - w ∈ LinearMap.range (extension X (hg i) m) := by
    rw [range_extension_eq_ker_remove, LinearMap.mem_ker, map_sub, h i, sub_self]
  have aux (s : Finset ι) (S : Set X) (hs : S = ⋃ j ∈ s, A j) (hsf : S ⊆ F)
      (hx : z - w ∈ LinearMap.range (extension X hsf m)) : z - w = 0 := by
    induction s using Finset.induction_on generalizing S with
    | empty =>
      simp only [Set.biUnion_empty_finset] at hs
      subst S
      obtain ⟨x, hx⟩ := hx
      rw [← hx, empty_eq_zero X m x, map_zero]
    | @insert i s hi ih =>
      let B := ⋃ j ∈ s, A j
      have hbg : B ⊆ G i := by
        refine Set.iUnion_subset fun j ↦ Set.iUnion_subset fun hj ↦ ?_
        exact Set.subset_iUnion_of_subset j
          (Set.subset_iUnion_of_subset (show j ≠ i from fun e ↦ hi (e ▸ hj)) Set.Subset.rfl)
      have hB : IsClosed B := isClosed_biUnion_finset fun j _ ↦ hc j
      have hG : IsClosed (G i) :=
        isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦ hc j
      have hdG : Disjoint (A i) (G i) :=
        Set.disjoint_iUnion_right.mpr fun j ↦ Set.disjoint_iUnion_right.mpr fun hji ↦ hd hji.symm
      have hf : F = A i ∪ G i := by
        refine Set.Subset.antisymm (Set.iUnion_subset fun j ↦ ?_)
          (Set.union_subset (Set.subset_iUnion A i) (hg i))
        by_cases hji : j = i
        · exact hji ▸ Set.subset_union_left
        · exact (Set.subset_iUnion_of_subset j
            (Set.subset_iUnion (fun _ : j ≠ i ↦ A j) hji)).trans Set.subset_union_right
      rw [Finset.set_biUnion_insert] at hs
      exact ih B rfl (hbg.trans (hg i))
        (discard X (hc i) hB hG hdG hs hf hbg hsf (hg i) m (z - w) hx (hz i))
  apply sub_eq_zero.mp
  apply aux Finset.univ F (by simp [F]) Set.Subset.rfl
  exact ⟨z - w, by rw [extension_self]; rfl⟩

end HodgeConjecture.SingularSupports

end
