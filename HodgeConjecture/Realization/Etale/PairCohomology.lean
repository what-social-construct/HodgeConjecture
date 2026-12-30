module

public import HodgeConjecture.Realization.Etale.LineClutch
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Mayer–Vietoris at the total space on the big étale site

For a covering pair of monomorphisms with its actual pullback, the kernel
of joint restriction in positive degree is exactly the image of the
boundary from the overlap. No vanishing on the two charts is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtalePair

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
open EtaleCohomology

attribute [local instance] grothendieck

variable (F : SiteSheaf) (S : Square Scheme.{0})

/-- The kernel of simultaneous restriction to both charts. -/
def pairKernel (n : ℕ) : AddSubgroup (H F n S.X₄) where
  carrier := {x | ((cohomology n).obj F).map S.f₂₄.op x = 0 ∧
    ((cohomology n).obj F).map S.f₃₄.op x = 0}
  zero_mem' := ⟨map_zero _, map_zero _⟩
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨by rw [map_add, hx, hy, add_zero], by rw [map_add, hx', hy', add_zero]⟩
  neg_mem' := by
    rintro x ⟨hx, hx'⟩
    exact ⟨by rw [map_neg, hx, neg_zero], by rw [map_neg, hx', neg_zero]⟩

theorem mem_pairKernel (n : ℕ) (x : H F n S.X₄) :
    x ∈ pairKernel F S n ↔ ((cohomology n).obj F).map S.f₂₄.op x = 0 ∧
      ((cohomology n).obj F).map S.f₃₄.op x = 0 := Iff.rfl

/-- The difference of the overlaps followed by the sum from the charts. -/
def sequence : ShortComplex SiteSheaf where
  X₁ := free.obj S.X₁
  X₂ := free.obj S.X₂ ⊞ free.obj S.X₃
  X₃ := free.obj S.X₄
  f := biprod.lift (free.map S.f₁₂) (-free.map S.f₁₃)
  g := biprod.desc (free.map S.f₂₄) (free.map S.f₃₄)
  zero := (S.map free).cokernelCofork.condition

private theorem pull_eq_zero_iff (n : ℕ) (x : H F n S.X₄) :
    (Ext.mk₀ (sequence S).g).comp x (zero_add n) = 0 ↔ x ∈ pairKernel F S n := by
  let e : Ext.{1} (sequence S).X₂ F n ≃+ H F n S.X₂ × H F n S.X₃ := Ext.biprodAddEquiv
  rw [← e.injective.eq_iff, map_zero, Prod.ext_iff, mem_pairKernel]
  change (Ext.mk₀ biprod.inl).comp ((Ext.mk₀ (sequence S).g).comp x (zero_add n)) (zero_add n) = 0 ∧
    (Ext.mk₀ biprod.inr).comp ((Ext.mk₀ (sequence S).g).comp x (zero_add n)) (zero_add n) = 0 ↔ _
  rw [Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc]
  dsimp only [sequence]
  rw [biprod.inl_desc, biprod.inr_desc]
  rfl

variable [Mono S.f₂₄] [Mono S.f₃₄] (pb : S.IsPullback)
  (cover : Sieve.ofTwoArrows S.f₂₄ S.f₃₄ ∈ Scheme.etaleTopology S.X₄)

include pb cover in
theorem sequence_shortExact : (sequence S).ShortExact := by
  have hx := (sequence S).exact_and_epi_g_iff_g_is_cokernel.mpr
    ⟨(EtaleLine.free_pushout S pb cover).isColimitCokernelCofork⟩
  refine ShortComplex.ShortExact.mk' hx.1 ?_ hx.2
  have : Mono S.f₁₂ := pb.mono_fst_of_mono
  have : Mono ((sequence S).f ≫ biprod.fst) := by
    dsimp only [sequence]
    rw [biprod.lift_fst]
    exact EtaleLine.free_mono _
  exact mono_of_mono _ biprod.fst

/-- The connecting homomorphism from the overlap to the total space. -/
def boundary (i : ℕ) : H F i S.X₁ →+ H F (i + 1) S.X₄ :=
  (sequence_shortExact S pb cover).extClass.precomp F (add_comm 1 i)

/-- Exactness in degree i + 1 at the total space. -/
theorem exists_boundary_iff (i : ℕ) (x : H F (i + 1) S.X₄) :
    (∃ a, boundary F S pb cover i a = x) ↔
      ((cohomology (i + 1)).obj F).map S.f₂₄.op x = 0 ∧
      ((cohomology (i + 1)).obj F).map S.f₃₄.op x = 0 := by
  rw [← mem_pairKernel, ← pull_eq_zero_iff]
  constructor
  · rintro ⟨a, rfl⟩
    exact (sequence_shortExact S pb cover).comp_extClass_assoc a (add_comm 1 i)
  · intro hx
    exact Ext.contravariant_sequence_exact₃ (sequence_shortExact S pb cover) F x hx (add_comm 1 i)

theorem range_boundary (i : ℕ) :
    (boundary F S pb cover i).range = pairKernel F S (i + 1) := by
  ext x
  exact exists_boundary_iff F S pb cover i x

include pb cover in
theorem finite_pairKernel (i : ℕ) [Finite (H F i S.X₁)] :
    Finite (pairKernel F S (i + 1)) := by
  rw [← range_boundary F S pb cover i]
  exact Finite.of_surjective _ (boundary F S pb cover i).rangeRestrict_surjective

include pb cover in
theorem card_pairKernel_le (i : ℕ) [Finite (H F i S.X₁)] :
    Nat.card (pairKernel F S (i + 1)) ≤ Nat.card (H F i S.X₁) := by
  rw [← range_boundary F S pb cover i]
  exact Nat.card_le_card_of_surjective _ (boundary F S pb cover i).rangeRestrict_surjective

/-- If both charts have zero cohomology in degree i, the boundary identifies
overlap cohomology in degree i with the joint restriction kernel in degree i + 1. -/
theorem boundary_injective (i : ℕ) [Subsingleton (H F i S.X₂)] [Subsingleton (H F i S.X₃)] :
    Function.Injective (boundary F S pb cover i) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro a ha
  obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₁ (sequence_shortExact S pb cover)
    F a (add_comm 1 i) ha
  let e : Ext.{1} (sequence S).X₂ F i ≃+ H F i S.X₂ × H F i S.X₃ := Ext.biprodAddEquiv
  have h : b = 0 := e.injective (Subsingleton.elim _ _)
  rw [h, Ext.comp_zero] at hb
  exact hb.symm

include pb cover in
/-- When all overlap sections extend from the first chart, a degree-one
class is zero as soon as both its restrictions vanish. -/
theorem first_eq_zero (hs : Function.Surjective (F.obj.map S.f₁₂.op))
    (x : H F 1 S.X₄)
    (hx : ((cohomology 1).obj F).map S.f₂₄.op x = 0)
    (hy : ((cohomology 1).obj F).map S.f₃₄.op x = 0) : x = 0 := by
  obtain ⟨a, rfl⟩ := (exists_boundary_iff F S pb cover 0 x).mpr ⟨hx, hy⟩
  obtain ⟨b, rfl⟩ := Ext.addEquiv₀.symm.surjective a
  obtain ⟨w, hw⟩ := hs (freeSections S.X₁ F b)
  obtain ⟨u, rfl⟩ := (freeSections S.X₂ F).surjective w
  rw [← EtaleLine.freeSections_pull] at hw
  have hb : (sequence S).f ≫ biprod.fst ≫ u = b := by
    dsimp only [sequence]
    rw [biprod.lift_fst_assoc]
    exact (freeSections _ F).injective hw
  change (sequence_shortExact S pb cover).extClass.comp (Ext.mk₀ b) (add_zero 1) = 0
  rw [← hb, ← Ext.mk₀_comp_mk₀]
  exact (sequence_shortExact S pb cover).extClass_comp_assoc (Ext.mk₀ (biprod.fst ≫ u))

end HodgeConjecture.EtalePair
