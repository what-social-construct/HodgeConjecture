module

public import HodgeConjecture.Realization.ClopenNaturality
import Mathlib.Tactic.Module

/-!
# Sign change on one clopen component

Subtract twice the extension by zero of the restriction to the first
component. On cycles and Chow this uses the closed immersion pushforward.
On Betti cohomology it uses the independent Mayer–Vietoris splitting.
A support-respecting ambient cycle map intertwines these involutions.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ClopenReflection

open AlgebraicGeometry CategoryTheory SchemeCycles ClopenChow ClopenBetti

private theorem involutive {M : Type*} [AddCommGroup M] [Module ℚ M]
    (P : Module.End ℚ M) (hp : ∀ x, P (P x) = P x) :
    Function.Involutive (1 - (2 : ℚ) • P : Module.End ℚ M) := by
  intro x
  change x - (2 : ℚ) • P x - (2 : ℚ) • P (x - (2 : ℚ) • P x) = x
  rw [map_sub, map_smul, hp]
  module

section Cycles

universe u

variable {U V Y : Scheme.{u}} (δ : DimensionFunction Y)
  (i : U ⟶ Y) (j : V ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
  (h : Set.range i.base = (Set.range j.base)ᶜ) (n : ℤ)

/-- Restriction followed by extension by zero on actual homogeneous cycles. -/
def rawProjector : Module.End ℚ (cyclesOfDegree ℚ δ n) :=
  letI := ClopenChow.isClosedImmersion i j h
  (gradedClosedImmersionPushforwardWithCoefficients ℚ (δ.comapOpenImmersion i) δ i
    (fun W ↦ (supportDegree_comapClosedImmersion δ i W).symm) n).comp
    (gradedOpenRestriction ℚ δ i n)

def raw : Module.End ℚ (cyclesOfDegree ℚ δ n) :=
  1 - (2 : ℚ) • rawProjector δ i j h n

theorem raw_involutive : Function.Involutive (raw δ i j h n) := by
  let := ClopenChow.isClosedImmersion i j h
  apply involutive (rawProjector δ i j h n)
  intro c
  apply Subtype.ext
  exact congrArg (closedImmersionPushforward ℚ i)
    (restriction_push_self i ℚ (openRestriction ℚ i c.val))

variable [IsNoetherian Y]

def chow : Module.End ℚ (RationalChowGroup δ n) :=
  letI := ClopenChow.isClosedImmersion i j h
  1 - (2 : ℚ) • rationalChowProjector δ i n

/-- The raw reflection descends through rational equivalence. -/
theorem class_raw (c : cyclesOfDegree ℚ δ n) :
    rationalClassMap δ n (raw δ i j h n c) = chow δ i j h n (rationalClassMap δ n c) := by
  change rationalClassMap δ n (c - (2 : ℚ) • rawProjector δ i j h n c) = _
  rw [map_sub, map_smul]
  rfl

theorem chow_involutive : Function.Involutive (chow δ i j h n) := by
  intro z
  obtain ⟨c, rfl⟩ := rationalClassMap_surjective δ n z
  rw [← class_raw, ← class_raw, raw_involutive δ i j h n c]

theorem chow_restrict (z : RationalChowGroup δ n) :
    rationalChowEquiv δ i j h n (chow δ i j h n z) =
      (-rationalChowOpenRestriction δ i n z, rationalChowOpenRestriction δ j n z) := by
  let := ClopenChow.isClosedImmersion i j h
  let := ClopenChow.isClosedImmersion j i (complementary_symm i j h)
  have hz : rationalChowOpenRestriction δ j n (rationalChowProjector δ i n z) = 0 :=
    LinearMap.congr_fun (rationalChowRestriction_push_cross δ i j h n).2 _
  have he : rationalChowOpenRestriction δ i n (rationalChowProjector δ i n z) =
      rationalChowOpenRestriction δ i n z :=
    rationalChowRestriction_push_self δ i n _
  change rationalChowEquiv δ i j h n (z - (2 : ℚ) • rationalChowProjector δ i n z) = _
  rw [rationalChowEquiv_apply, map_sub, map_smul, he, map_sub, map_smul, hz,
    smul_zero, sub_zero]
  exact Prod.ext (by dsimp only; module) rfl

/-- With no residual component, reflection is global negation. -/
theorem chow_empty_complement [IsEmpty V] (z : RationalChowGroup δ n) :
    chow δ i j h n z = -z := by
  let := openImmersion_isNoetherian j
  let := rationalChowGroup_subsingleton (δ.comapOpenImmersion j) n
  apply (rationalChowEquiv δ i j h n).injective
  rw [chow_restrict, rationalChowEquiv_apply, map_neg]
  exact Prod.ext rfl (Subsingleton.elim _ _)

end Cycles

variable {U V Y : Scheme.{0}} (p : Y ⟶ Spec (.of ℂ)) (δ : DimensionFunction Y)
  (i : U ⟶ Y) (j : V ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
  (h : Set.range i.base = (Set.range j.base)ᶜ) (n : ℤ) (m : ℕ)

/-- Extension by zero in the Betti splitting, independent of the cycle map. -/
def bettiProjector : Module.End ℚ (SchemeBetti.Cohomology p m) :=
  let e := cohomologyEquiv p i j h m
  e.symm.toLinearMap.comp ((LinearMap.fst ℚ _ _).prod 0 |>.comp e.toLinearMap)

theorem bettiProjector_apply (y : SchemeBetti.Cohomology p m) :
    bettiProjector p i j h m y =
      (cohomologyEquiv p i j h m).symm ((cohomologyEquiv p i j h m y).1, 0) := rfl

def betti : Module.End ℚ (SchemeBetti.Cohomology p m) :=
  1 - (2 : ℚ) • bettiProjector p i j h m

theorem betti_involutive : Function.Involutive (betti p i j h m) := by
  apply involutive (bettiProjector p i j h m)
  intro y
  rw [bettiProjector_apply, bettiProjector_apply, LinearEquiv.apply_symm_apply]

theorem betti_restrict (y : SchemeBetti.Cohomology p m) :
    let e := cohomologyEquiv p i j h m
    e (betti p i j h m y) = (-(e y).1, (e y).2) := by
  dsimp only
  change cohomologyEquiv p i j h m (y - (2 : ℚ) • bettiProjector p i j h m y) = _
  rw [map_sub, map_smul, bettiProjector_apply, LinearEquiv.apply_symm_apply]
  apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd] <;> module

variable [IsNoetherian Y] (L : RationalChowGroup δ n →ₗ[ℚ] SchemeBetti.Cohomology p m)
  (hL : OpenCycleClass.RespectsSupports p δ n m L)

include hL

theorem realize_chow (z : RationalChowGroup δ n) :
    L (chow δ i j h n z) = betti p i j h m (L z) := by
  let := ClopenChow.isClosedImmersion i j h
  let := ClopenChow.isClosedImmersion j i (complementary_symm i j h)
  have hp : L (rationalChowProjector δ i n z) = bettiProjector p i j h m (L z) := by
    rw [eq_cycleClass_restrict p δ i j h n m L hL]
    exact (glue_projectors δ i j h n (cohomologyEquiv p i j h m)
      (OpenCycleClass.restrict p δ n m L i hL) (OpenCycleClass.restrict p δ n m L j hL) z).1
  change L (z - (2 : ℚ) • rationalChowProjector δ i n z) = _
  rw [map_sub, map_smul, hp]
  rfl

theorem realize_raw (c : cyclesOfDegree ℚ δ n) :
    L (rationalClassMap δ n (raw δ i j h n c)) =
      betti p i j h m (L (rationalClassMap δ n c)) := by
  rw [class_raw, realize_chow p δ i j h n m L hL]

/-- The geometric sign change preserves the algebraic image in both directions. -/
theorem betti_mem_range_iff (y : SchemeBetti.Cohomology p m) :
    betti p i j h m y ∈ LinearMap.range L ↔ y ∈ LinearMap.range L := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨chow δ i j h n z, by rw [realize_chow p δ i j h n m L hL, hz, betti_involutive p i j h m y]⟩
  · rintro ⟨z,rfl⟩
    exact ⟨chow δ i j h n z, realize_chow p δ i j h n m L hL z⟩

end HodgeConjecture.ClopenReflection
