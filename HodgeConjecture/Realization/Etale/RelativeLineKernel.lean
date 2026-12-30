module

public import HodgeConjecture.Realization.Etale.OverlapCohomology
public import HodgeConjecture.Geometry.ProjectiveLineProductSections

/-!
# Degree-two classes trivial on both charts

The boundary of the punctured-line class accounts for the entire
two-chart kernel on the line. Pullback identifies that kernel with
the two-chart kernel over either base used for the quadric.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleRuling

open AlgebraicGeometry CategoryTheory Opposite EtaleCohomology CategoryTheory.Limits
open EtaleLine
open EtaleTate EtalePair

variable (ℓ : ℕ) [Fact ℓ.Prime]

abbrev lineKernel := pairKernel (mu ℓ 1) EtaleLine.square 2

private theorem pair_bound (S : Square Scheme.{0}) [Mono S.f₂₄] [Mono S.f₃₄]
    (hp : S.IsPullback) (hc : Sieve.ofTwoArrows S.f₂₄ S.f₃₄ ∈ Scheme.etaleTopology S.X₄)
    (h : Bounded (E ℓ 1 S.X₁) ℓ) : Bounded (pairKernel (mu ℓ 1) S 2) ℓ := by
  have := h.1
  exact ⟨finite_pairKernel _ S hp hc 1, (card_pairKernel_le _ S hp hc 1).trans h.2⟩

instance line_mono_x : Mono EtaleLine.square.f₂₄ := inferInstanceAs (Mono (projectiveLineXChart ℂ))
instance line_mono_y : Mono EtaleLine.square.f₃₄ := inferInstanceAs (Mono (projectiveLineYChart ℂ))

theorem line_kernel_bound : Bounded (lineKernel ℓ) ℓ :=
  pair_bound ℓ EtaleLine.square (projectiveLineOverlap_isPullback ℂ) charts_cover
    (punctured_bound ℓ)

def clutch : E ℓ 1 Overlap →+ E ℓ 2 line :=
  EtalePair.boundary (mu ℓ 1) EtaleLine.square (projectiveLineOverlap_isPullback ℂ)
    charts_cover 1

theorem clutch_injective : Function.Injective (clutch ℓ) := by
  have : Subsingleton (H (mu ℓ 1) 1 EtaleLine.square.X₂) := chart_first ℓ
  have : Subsingleton (H (mu ℓ 1) 1 EtaleLine.square.X₃) := chart_first ℓ
  exact boundary_injective (mu ℓ 1) EtaleLine.square (projectiveLineOverlap_isPullback ℂ)
    charts_cover 1

def lineClass (k : Fin ℓ) : lineKernel ℓ :=
  ⟨clutch ℓ (puncturedClass ℓ k),
    (exists_boundary_iff (mu ℓ 1) EtaleLine.square (projectiveLineOverlap_isPullback ℂ)
      charts_cover 1 _).mp ⟨_, rfl⟩⟩

theorem lineClass_injective : Function.Injective (lineClass ℓ) := by
  intro a b e
  exact punctured_injective ℓ (clutch_injective ℓ (congrArg Subtype.val e))

theorem lineKernel_card : Nat.card (lineKernel ℓ) = ℓ := by
  have := (line_kernel_bound ℓ).1
  refine le_antisymm (line_kernel_bound ℓ).2 ?_
  have h := Nat.card_le_card_of_injective _ (lineClass_injective ℓ)
  rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at h

variable {B : Scheme.{0}} (b : B ⟶ pt)

abbrev relativeKernel := pairKernel (mu ℓ 1) (coverSquare b) 2

theorem relative_mem (x : E ℓ 2 (pullback b pL)) :
    x ∈ relativeKernel ℓ b ↔ res ℓ 2 (left b) x = 0 ∧ res ℓ 2 (right b) x = 0 := Iff.rfl

/-- Pull back a class trivial on both charts to the relative line. -/
def liftLine (x : lineKernel ℓ) : relativeKernel ℓ b := by
  refine ⟨res ℓ 2 (pullback.snd b pL) x.val, (relative_mem ℓ b _).mpr ?_⟩
  have h : res ℓ 2 (projectiveLineXChart ℂ) x.val = 0 ∧
      res ℓ 2 (projectiveLineYChart ℂ) x.val = 0 := x.property
  constructor
  · rw [res_res, show left b ≫ pullback.snd b pL =
        pullback.snd b pA ≫ projectiveLineXChart ℂ by simp [left, baseMap],
      ← res_res, h.1, map_zero]
  · rw [res_res, show right b ≫ pullback.snd b pL =
        pullback.snd b pA ≫ projectiveLineYChart ℂ by simp [right, baseMap],
      ← res_res, h.2, map_zero]

theorem liftLine_injective (s : pt ⟶ B) (hs : s ≫ b = 𝟙 pt) :
    Function.Injective (liftLine ℓ b) := by
  let j : line ⟶ pullback b pL :=
    pullback.lift (pL ≫ s) (𝟙 _) (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  have hi := res_injective ℓ 2 (pullback.snd b pL) j (pullback.lift_snd _ _ _)
  intro x y e
  exact Subtype.ext (hi (congrArg Subtype.val e))

theorem liftLine_surjective (s : pt ⟶ B) (hs : s ≫ b = 𝟙 pt)
    (h : Bounded (E ℓ 1 (pullback b pG)) ℓ) : Function.Surjective (liftLine ℓ b) :=
  (pair_bound ℓ (coverSquare b) (coverSquare_pb b) (coverSquare_mem b) h).exhaust
    (liftLine_injective ℓ b s hs) (lineClass ℓ) (lineClass_injective ℓ)

theorem liftLine_affine : Function.Surjective (liftLine ℓ pA) :=
  liftLine_surjective ℓ pA (oneG ≫ projectiveLinePuncturedChart ℂ)
    (by rw [Category.assoc]; exact oneG_over) (affine_overlap_bound ℓ)

theorem liftLine_projective : Function.Surjective (liftLine ℓ pL) :=
  liftLine_surjective ℓ pL (projectiveLineZeroSection ℂ)
    (projectiveLineZeroSection_comp_structureMorphism ℂ) (projective_overlap_bound ℓ)

end HodgeConjecture.EtaleRuling
