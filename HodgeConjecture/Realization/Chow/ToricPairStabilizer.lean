module

public import HodgeConjecture.Realization.Chow.ToricDeckSupport
public import HodgeConjecture.Realization.Chow.ToricFlipSupport

/-!
# Exclusion by the stabilizer of an unordered pair

The full group need not preserve a surviving quotient vector up to sign.
The stabilizer of its two endpoints already does that for each signed
probe. On a connected source the simultaneous flip equations single out
one ordered coordinate. The stabilizer would have to fix both of its
distinct endpoints individually. Only transport of the closed images is
used here.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ToricResidualExclusion

open AlgebraicGeometry CategoryTheory DiagonalToric
open SplitChowCorrespondence SplitResidualProbes SplitResidualObstruction

variable {I G : Type} [Group G] [DecidableEq I] [Fintype I]
    {Y : Scheme.{0}} [ConnectedSpace Y]

/-- All nonzero coordinates on the closed image have the same two
endpoints, in the same order. -/
theorem one_arrow_on_closure [Nontrivial I] (f : Y ⟶ variety ℚ I)
    (hf : ∀ t, f ≫ flipAction t = f) :
    ∃ a b : I, a ≠ b ∧ ∀ z ∈ closure (Set.range f), ∀ i j : I,
      supported ℚ z i j → i = a ∧ j = b := by
  choose a b h using fun y ↦ exists_supported ℚ (f y)
  let u (y : Y) := (a y, b y)
  have hu : IsLocallyConstant u := by
    apply IsLocallyConstant.iff_isOpen_fiber.mpr
    rintro ⟨i,j⟩
    have he : u ⁻¹' {(i,j)} = {y | supported ℚ (f y) i j} := by
      ext y
      change (a y, b y) = (i,j) ↔ supported ℚ (f y) i j
      rw [Prod.mk.injEq]
      exact ⟨fun ⟨hi,hj⟩ ↦ by rw [← hi,← hj]; exact h y,
        supported_unique_of_all_flips f hf y (h y)⟩
    rw [he]
    exact (Proj.basicOpen (grades ℚ I) (entry ℚ i j)).isOpen.preimage f.continuous
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  obtain ⟨t,ht⟩ := exists_ne (a y)
  refine ⟨a y,b y,fun e ↦ ?_,?_⟩
  · apply not_mem_chart_of_translation_fixed ℚ (a y) (flipCharacter (a y))
      (flipCharacter_ne_one ht.symm) f (hf _) y
    exact e.symm ▸ h y
  · intro z hz i j hzij
    by_contra hne
    have hc : closure (Set.range f) ⊆
        (Proj.basicOpen (grades ℚ I) (entry ℚ i j)).carrierᶜ := by
      apply closure_minimal _ (Proj.basicOpen (grades ℚ I) (entry ℚ i j)).isOpen.isClosed_compl
      rintro _ ⟨w,rfl⟩ hw
      obtain ⟨hi,hj⟩ := supported_unique_of_all_flips f hf w hw (h w)
      have e := hu.apply_eq_of_preconnectedSpace w y
      exact hne ⟨hi.trans (congrArg Prod.fst e),hj.trans (congrArg Prod.snd e)⟩
    exact hc hz hzij

variable (K : Type) [Field K] {Z H : Type*} [AddCommGroup Z] [Module ℚ Z]
    [AddCommGroup H] [Module ℚ H] (cl : Z →ₗ[ℚ] H) (L : EndAlgebra K I →ₗ[ℚ] H)
    (S : Support K cl L Y) (ρ : G →* Equiv.Perm I)

local notation "q" => obstruction K cl L

/-- A surviving edge forces two distinct fixed labels for its unordered
pair stabilizer. These labels may differ from the original endpoints. -/
theorem survivor_forces_two_fixed_labels (hq : RelabelsQuadratics K cl L S ρ)
    (hc : RelabelsProbe K cl L S ρ (cubic K)) {i j : I} (hij : i ≠ j)
    (ha : q (edge K i j) ≠ 0) :
    ∃ a b : I, a ≠ b ∧ ∀ g, PreservesPair (ρ g) i j → ρ g a = a ∧ ρ g b = b := by
  let : Nontrivial I := ⟨i,j,hij⟩
  obtain ⟨P,hP,hp,hf,hs⟩ := signed_probe_of_survivor K cl L S hij ha
  have hr : RelabelsProbe K cl L S ρ P := by
    rcases hP with rfl | rfl
    · exact hq
    · exact hc
  obtain ⟨a,b,hab,hu⟩ := one_arrow_on_closure (S.point _ hp) hf
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  let z := S.point _ hp y
  have hz : z ∈ locus K cl L S hp := subset_closure (Set.mem_range_self y)
  obtain ⟨s,t,hst⟩ := exists_supported ℚ z
  obtain ⟨rfl,rfl⟩ := hu z hz s t hst
  refine ⟨_,_,hab,fun g hg ↦ ?_⟩
  obtain ⟨hb,he⟩ := hs (ρ g) hg
  have hm := hr g i j hij hp hb hz
  unfold locus at hm
  rw [he] at hm
  exact hu _ hm _ _ ((supported_relabel ℚ (ρ g) z _ _).mpr hst)

/-- At most one label is fixed pointwise by each unordered pair stabilizer. -/
def SmallPairFixedSets : Prop :=
  ∀ i j : I, i ≠ j → Set.Subsingleton {a : I | ∀ g, PreservesPair (ρ g) i j → ρ g a = a}

theorem vanishes_of_pair_stabilizers (ht : SmallPairFixedSets ρ)
    (hq : RelabelsQuadratics K cl L S ρ) (hc : RelabelsProbe K cl L S ρ (cubic K)) :
    Vanishes K cl L := by
  intro i j hij
  by_contra ha
  obtain ⟨a,b,hab,h⟩ := survivor_forces_two_fixed_labels K cl L S ρ hq hc hij ha
  exact hab (ht i j hij (x := a) (y := b)
    (fun g hg ↦ (h g hg).1) (fun g hg ↦ (h g hg).2))

omit [Fintype I] in
/-- The endpoint swap moves both endpoints. Swapping two distinct
remaining labels moves them while preserving the original pair. -/
theorem smallPairFixedSets_of_swaps (hs : ∀ i j : I, ∃ g, ρ g = Equiv.swap i j) :
    SmallPairFixedSets ρ := by
  intro i j hij a ha b hb
  obtain ⟨g,hg⟩ := hs i j
  have hp : PreservesPair (ρ g) i j := by
    rw [hg]
    exact .inr ⟨Equiv.swap_apply_left _ _,Equiv.swap_apply_right _ _⟩
  have ne (x : I) (h : ρ g x = x) : i ≠ x ∧ j ≠ x := by
    rw [hg] at h
    exact ⟨fun e ↦ Equiv.swap_apply_ne_self_iff.mpr ⟨hij,.inl e.symm⟩ h,
      fun e ↦ Equiv.swap_apply_ne_self_iff.mpr ⟨hij,.inr e.symm⟩ h⟩
  obtain ⟨hia,hja⟩ := ne a (ha g hp)
  obtain ⟨hib,hjb⟩ := ne b (hb g hp)
  obtain ⟨r,hr⟩ := hs a b
  have hp' : PreservesPair (ρ r) i j := by
    rw [hr]
    exact .inl ⟨Equiv.swap_apply_of_ne_of_ne hia hib,Equiv.swap_apply_of_ne_of_ne hja hjb⟩
  have h := ha r hp'
  rw [hr,Equiv.swap_apply_left] at h
  exact h.symm

omit [Fintype I] [DecidableEq I] in
/-- For a transitive action by commuting involutions, some element swaps
the endpoints. It cannot fix any label because it commutes with every
translation. This applies to elementary abelian two-group covers. -/
theorem smallPairFixedSets_of_involutions (ht : ∀ i j : I, ∃ g, ρ g i = j)
    (h₂ : ∀ g i, ρ g (ρ g i) = i)
    (hcomm : ∀ g h i, ρ g (ρ h i) = ρ h (ρ g i)) : SmallPairFixedSets ρ := by
  intro i j hij a ha b _
  obtain ⟨g,hg⟩ := ht i j
  obtain ⟨h,hh⟩ := ht a i
  have hp : PreservesPair (ρ g) i j := .inr ⟨hg, by rw [← hg, h₂]⟩
  have hf : ρ g i = i := by rw [← hh, hcomm, ha g hp]
  exact (hij (hf.symm.trans hg)).elim

/-- No assumption of two-transitivity or faithfulness on the cosets. -/
theorem smallPairFixedSets_of_galois_involutions {Γ : Type} [CommGroup Γ]
    (D : Subgroup Γ) (h₂ : ∀ g : Γ, g * g = 1) : SmallPairFixedSets (sheetPerm D) := by
  apply smallPairFixedSets_of_involutions (sheetPerm D) (sheetPerm_transitive D)
  · intro g i
    change (sheetPerm D g * sheetPerm D g) i = i
    rw [← map_mul, h₂, map_one]
    rfl
  · intro g h i
    change (sheetPerm D g * sheetPerm D h) i = (sheetPerm D h * sheetPerm D g) i
    rw [← map_mul, ← map_mul, mul_comm g]

/-- For the full permutation group, transport on both signed families
is equivalent to vanishing. The reverse direction is vacuous. -/
theorem full_transport_iff_vanishes :
    let π := MonoidHom.id (Equiv.Perm I)
    (RelabelsQuadratics K cl L S π ∧ RelabelsProbe K cl L S π (cubic K)) ↔
      Vanishes K cl L := by
  intro π
  constructor
  · rintro ⟨hq,hc⟩
    exact vanishes_of_pair_stabilizers K cl L S π
      (smallPairFixedSets_of_swaps π (fun i j ↦ ⟨Equiv.swap i j,rfl⟩)) hq hc
  · intro hv
    constructor
    · intro g a c hac ha
      exact (ha (by rw [quadratic_eq K hac, map_neg, map_add, hv a c hac,
        hv c a hac.symm, add_zero, neg_zero])).elim
    · intro g a c hac ha
      exact (ha (by rw [cubic_eq K hac, map_sub, hv a c hac, hv c a hac.symm, sub_self])).elim

end HodgeConjecture.ToricResidualExclusion
