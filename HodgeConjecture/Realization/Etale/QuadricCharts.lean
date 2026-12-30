module

public import HodgeConjecture.Realization.Etale.RelativeLineKernel
public import HodgeConjecture.Realization.Etale.QuadricPrime

/-!
# Which degree-two classes vanish on the four affine planes?

We compute the joint kernel of the four chart restrictions without
estimating total cohomology. It is a direct sum of the two pullbacks
of the two-chart kernel on the projective line.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleRuling

open AlgebraicGeometry CategoryTheory Opposite EtaleCohomology CategoryTheory.Limits
open EtaleLine
open EtaleTate QuadricEtale

abbrev quadric := projectiveLineProduct ℂ
abbrev strip := pullback pL pA

/-- The two affine charts, with false indexing the X-chart. -/
def patch {B : Scheme.{0}} (b : B ⟶ pt) (i : Bool) :
    pullback b pA ⟶ pullback b pL :=
  if i then right b else left b

/-- Chart i on the first factor and chart j on the second. The source
coordinates are ordered as second factor, first factor. -/
def corner (i j : Bool) : plane ⟶ quadric :=
  patch pA i ≫ (pullbackSymmetry pA pL).hom ≫ patch pL j

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Vanishing on all four affine product charts. -/
def ChartZero (x : E ℓ 2 quadric) : Prop :=
  ∀ i j, res ℓ 2 (corner i j) x = 0

abbrev firstClass (a : lineKernel ℓ) : E ℓ 2 quadric :=
  res ℓ 2 (pullback.fst pL pL) a.val

abbrev secondClass (a : lineKernel ℓ) : E ℓ 2 quadric :=
  res ℓ 2 (pullback.snd pL pL) a.val

private theorem first_restrict (j : Bool) (a : lineKernel ℓ) :
    res ℓ 2 (patch pL j) (firstClass ℓ a) = res ℓ 2 (pullback.fst pL pA) a.val := by
  rw [firstClass, res_res]
  have h : patch pL j ≫ pullback.fst pL pL = pullback.fst pL pA := by
    cases j <;> simp [patch, left, right, baseMap]
  rw [h]

private theorem second_restrict (j : Bool) (a : lineKernel ℓ) :
    res ℓ 2 (patch pL j) (secondClass ℓ a) = 0 := by
  have h := (relative_mem ℓ pL _).mp (liftLine ℓ pL a).property
  cases j
  · exact h.1
  · exact h.2

def chartPair (ab : lineKernel ℓ × lineKernel ℓ) : E ℓ 2 quadric :=
  firstClass ℓ ab.1 + secondClass ℓ ab.2

theorem chartPair_injective : Function.Injective (chartPair ℓ) := by
  have := point ℓ 1
  intro a b e
  have h : (a.1.val, a.2.val) = (b.1.val, b.2.val) :=
    (QuadricTorsion.sections_leftInverse ℓ 1).injective e
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

theorem chartPair_zero (ab : lineKernel ℓ × lineKernel ℓ) : ChartZero ℓ (chartPair ℓ ab) := by
  intro i j
  rw [corner, ← res_res, ← res_res, chartPair, map_add, first_restrict, second_restrict, add_zero,
    res_res ℓ 2 (pullbackSymmetry pA pL).hom (pullback.fst pL pA),
    pullbackSymmetry_hom_comp_fst]
  have h := (relative_mem ℓ pA _).mp (liftLine ℓ pA ab.1).property
  cases i
  · exact h.1
  · exact h.2

private theorem restrict_strip (x : E ℓ 2 quadric) (hx : ChartZero ℓ x) (j : Bool) :
    ∃ a : lineKernel ℓ, res ℓ 2 (patch pL j) x =
      res ℓ 2 (pullback.fst pL pA) a.val := by
  let e := pullbackSymmetry pA pL
  let y := res ℓ 2 e.hom (res ℓ 2 (patch pL j) x)
  have hy : y ∈ relativeKernel ℓ pA := by
    apply (relative_mem ℓ pA _).mpr
    constructor
    · unfold y
      rw [res_res, res_res, Category.assoc]
      exact hx false j
    · unfold y
      rw [res_res, res_res, Category.assoc]
      exact hx true j
  obtain ⟨a, ha⟩ := liftLine_affine ℓ ⟨y, hy⟩
  refine ⟨a, res_injective ℓ 2 e.hom e.inv e.inv_hom_id ?_⟩
  have he : e.hom ≫ pullback.fst pL pA = pullback.snd pA pL :=
    pullbackSymmetry_hom_comp_fst _ _
  rw [res_res ℓ 2 e.hom (pullback.fst pL pA), he]
  exact (congrArg Subtype.val ha).symm

/-- The overlap detects the common coordinate on the two strips. -/
theorem chartZero_iff (x : E ℓ 2 quadric) :
    ChartZero ℓ x ↔ ∃ ab, chartPair ℓ ab = x := by
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := restrict_strip ℓ x hx false
    obtain ⟨a', ha'⟩ := restrict_strip ℓ x hx true
    have he : res ℓ 2 (pullback.fst pL pG) a.val = res ℓ 2 (pullback.fst pL pG) a'.val := by
      have h : res ℓ 2 (fromX pL) (res ℓ 2 (patch pL false) x) =
          res ℓ 2 (fromY pL) (res ℓ 2 (patch pL true) x) := by
        rw [res_res, res_res]
        exact congrArg (fun f ↦ res ℓ 2 f x) (coverSquare pL).fac
      rw [ha, ha', res_res, res_res,
        show fromX pL ≫ pullback.fst pL pA = pullback.fst pL pG by simp [fromX, baseMap],
        show fromY pL ≫ pullback.fst pL pA = pullback.fst pL pG by simp [fromY, baseMap]] at h
      exact h
    have haa : a = a' := Subtype.ext (res_injective ℓ 2 _ (atOne pL)
      (pullback.lift_fst _ _ _) he)
    subst a'
    have hr : x - firstClass ℓ a ∈ relativeKernel ℓ pL := by
      apply (relative_mem ℓ pL _).mpr
      change res ℓ 2 (patch pL false) _ = 0 ∧ res ℓ 2 (patch pL true) _ = 0
      constructor
      · rw [map_sub, ha, first_restrict, sub_self]
      · rw [map_sub, ha', first_restrict, sub_self]
    obtain ⟨b, hb⟩ := liftLine_projective ℓ ⟨_, hr⟩
    have h : secondClass ℓ b = x - firstClass ℓ a := congrArg Subtype.val hb
    exact ⟨(a,b), by change firstClass ℓ a + secondClass ℓ b = x; rw [h, add_comm, sub_add_cancel]⟩
  · rintro ⟨ab, rfl⟩
    exact chartPair_zero ℓ ab

/-- Exactly ℓ² classes vanish on the four charts. -/
theorem chartZero_card : Nat.card {x : E ℓ 2 quadric // ChartZero ℓ x} = ℓ ^ 2 := by
  let f : lineKernel ℓ × lineKernel ℓ → {x : E ℓ 2 quadric // ChartZero ℓ x} :=
    fun ab ↦ ⟨chartPair ℓ ab, chartPair_zero ℓ ab⟩
  have hb : Function.Bijective f := by
    constructor
    · exact fun _ _ h ↦ chartPair_injective ℓ (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      obtain ⟨ab, ha⟩ := (chartZero_iff ℓ x).mp hx
      exact ⟨ab, Subtype.ext ha⟩
  rw [← Nat.card_eq_of_bijective f hb, Nat.card_prod, lineKernel_card, sq]

/-- The remaining size bound is equivalent to zero restriction to every plane. -/
theorem primeBound_iff_chartZero :
    PrimeQuadricBound ℓ ↔ ∀ x : E ℓ 2 quadric, ChartZero ℓ x := by
  let e := (stageEquiv ℓ 2 quadric 1).toEquiv
  have hcard : Nat.card (lineKernel ℓ × lineKernel ℓ) = ℓ ^ 2 := by
    rw [Nat.card_prod, lineKernel_card, sq]
  have := (line_kernel_bound ℓ).1
  constructor
  · intro h x
    have := h.1
    have : Finite (E ℓ 2 quadric) := Finite.of_equiv _ e.symm
    have hb : Nat.card (E ℓ 2 quadric) ≤ Nat.card (lineKernel ℓ × lineKernel ℓ) := by
      rw [hcard]
      exact (Nat.card_congr e).le.trans h.2
    exact (chartZero_iff ℓ x).mpr
      (((chartPair_injective ℓ).bijective_of_nat_card_le hb).surjective x)
  · intro h
    have hs : Function.Surjective (chartPair ℓ) := fun x ↦ (chartZero_iff ℓ x).mp (h x)
    have ht := e.surjective.comp hs
    exact ⟨Finite.of_surjective _ ht, (Nat.card_le_card_of_surjective _ ht).trans hcard.le⟩

theorem kummerPair_surjective_iff_chartZero :
    Function.Surjective (kummerPair ℓ 1) ↔ ∀ x : E ℓ 2 quadric, ChartZero ℓ x :=
  (primeBound_iff_kummerPair_surjective ℓ).symm.trans (primeBound_iff_chartZero ℓ)

end HodgeConjecture.EtaleRuling
