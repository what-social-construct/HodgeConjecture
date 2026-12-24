module

public import HodgeConjecture.Realization.Betti.SupportProjector
public import Mathlib.LinearAlgebra.Prod

/-!
# The two absolute support images modulo their overlap

For disjoint closed A and B, addition identifies the two reduced
images with the reduced image of their union. All three images live
inside the same quotient of absolute cohomology. The inverse takes the
two components of any supported lift and reduces them separately.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.SingularSupports

open LinearMap Submodule

variable (X : Type) [TopologicalSpace X] {A B : Set X}
  (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B)

include hA hB hd in
theorem range_forget_union (m : ℕ) :
    range (forget X (A ∪ B) m) = range (forget X A m) ⊔ range (forget X B m) := by
  ext w
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨a,b⟩, rfl⟩ := (disjointSupportEquiv X hA hB hd m).surjective z
    exact ⟨_, mem_range_self _ a, _, mem_range_self _ b,
      (forget_disjointSupportEquiv X hA hB hd m (a,b)).symm⟩
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact ⟨_, forget_disjointSupportEquiv X hA hB hd m (a,b)⟩

variable (k : ℕ)

local notation "J" => range (projectedResidue X hA hB hd k)
local notation "q" => Submodule.mkQ J
local notation "r₁" => LinearMap.comp q (forget X A (k + 1))
local notation "r₂" => LinearMap.comp q (forget X B (k + 1))
local notation "r" => LinearMap.comp q (forget X (A ∪ B) (k + 1))

/-- For F equal to A, B or the union, this identifies the range in the
ambient quotient with the quotient of the original image by J. -/
def supportImageQuotientEquiv (F : Set X) :
    let U := range (forget X F (k + 1))
    (U ⧸ (J).comap U.subtype) ≃ₗ[ℚ] range ((q).comp (forget X F (k + 1))) := by
  let U := range (forget X F (k + 1))
  let g := (q).comp U.subtype
  have hker : (J).comap U.subtype = ker g := by
    unfold g
    rw [ker_comp, Submodule.ker_mkQ]
  have hr : range g = range ((q).comp (forget X F (k + 1))) := by
    unfold g
    rw [range_comp, range_comp, range_subtype]
  exact (Submodule.quotEquivOfEq _ _ hker).trans
    (g.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hr))

theorem reducedImages_disjoint : Disjoint (range r₁) (range r₂) := by
  rw [range_comp, range_comp, disjoint_iff, Submodule.map_inf_eq_map_inf_comap,
    Submodule.comap_map_mkQ, ← inf_range_forget_eq_range_projectedResidue X hA hB hd k,
    sup_eq_right.mpr inf_le_right, Submodule.mkQ_map_self]

/-- Addition on the two reduced absolute images is a linear bijection. -/
def reducedSupportEquiv : (range r₁ × range r₂) ≃ₗ[ℚ] range r := by
  let a := (range r₁).subtype.coprod (range r₂).subtype
  have hi : Function.Injective a := by
    unfold a
    rw [← ker_eq_bot, ker_coprod_of_disjoint_range, ker_subtype, ker_subtype, Submodule.prod_bot]
    rw [range_subtype, range_subtype]
    exact reducedImages_disjoint X hA hB hd k
  have hr : range a = range r := by
    unfold a
    rw [range_coprod, range_subtype, range_subtype, range_comp, range_comp, range_comp,
      range_forget_union X hA hB hd, Submodule.map_sup]
  exact (LinearEquiv.ofInjective a hi).trans (LinearEquiv.ofEq _ _ hr)

/-- Equivalently, addition gives (U/J) × (V/J) ≃ (U+V)/J.
The comaps express J as a submodule of each image. -/
def supportQuotientEquiv :
    let U := range (forget X A (k + 1))
    let V := range (forget X B (k + 1))
    let W := range (forget X (A ∪ B) (k + 1))
    ((U ⧸ (J).comap U.subtype) × (V ⧸ (J).comap V.subtype)) ≃ₗ[ℚ]
      (W ⧸ (J).comap W.subtype) :=
  ((supportImageQuotientEquiv X hA hB hd k A).prodCongr
    (supportImageQuotientEquiv X hA hB hd k B)).trans
      ((reducedSupportEquiv X hA hB hd k).trans
        (supportImageQuotientEquiv X hA hB hd k (A ∪ B)).symm)

theorem reducedSupportEquiv_apply (z : range r₁ × range r₂) :
    (reducedSupportEquiv X hA hB hd k z).val = z.1.val + z.2.val := rfl

/-- The inverse formula applies to every choice of the supported lift. -/
theorem reducedSupportEquiv_symm_apply
    (a : Supported X A (k + 1)) (b : Supported X B (k + 1)) :
    (reducedSupportEquiv X hA hB hd k).symm
      ((r).rangeRestrict (disjointSupportEquiv X hA hB hd (k + 1) (a,b))) =
        ((r₁).rangeRestrict a, (r₂).rangeRestrict b) := by
  apply (reducedSupportEquiv X hA hB hd k).symm_apply_eq.mpr
  apply Subtype.ext
  change q (forget X (A ∪ B) (k + 1) _) = q (forget X A (k + 1) a) + q (forget X B (k + 1) b)
  rw [forget_disjointSupportEquiv, map_add]

/-- In the reduced coordinates the descended projector keeps the first
component, for every representative of the absolute class. -/
theorem reducedSupportEquiv_projector (p : Module.End ℚ (range r))
    (hp : p.comp (r).rangeRestrict =
      (r).rangeRestrict.comp (leftProjector X hA hB hd (k + 1)))
    (z : range r₁ × range r₂) :
    p (reducedSupportEquiv X hA hB hd k z) = reducedSupportEquiv X hA hB hd k (z.1, 0) := by
  obtain ⟨⟨_, a, rfl⟩, ⟨_, b, rfl⟩⟩ := z
  have h := LinearMap.congr_fun hp (disjointSupportEquiv X hA hB hd (k + 1) (a,b))
  rw [comp_apply, comp_apply, leftProjector_apply] at h
  have ha := (reducedSupportEquiv X hA hB hd k).symm_apply_eq.mp
    (reducedSupportEquiv_symm_apply X hA hB hd k a b)
  have hb := (reducedSupportEquiv X hA hB hd k).symm_apply_eq.mp
    (reducedSupportEquiv_symm_apply X hA hB hd k a 0)
  rw [ha, hb, map_zero] at h
  exact h

end HodgeConjecture.SingularSupports
