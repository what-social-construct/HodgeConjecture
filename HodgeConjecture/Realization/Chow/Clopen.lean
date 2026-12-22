module

public import HodgeConjecture.Cycles.ClopenChow

@[expose] public section

/-!
# Cycle-class maps on a complementary pair

For a split target, the two component maps determine the unique ambient
map with the required restrictions. Closed pushforward corresponds to
extension by zero in that splitting. The target and component maps remain
independent inputs, so the statement also applies to different target degrees.
-/

set_option autoImplicit false

noncomputable section

namespace HodgeConjecture.ClopenChow

open AlgebraicGeometry CategoryTheory SchemeCycles

universe u

variable {U V Y : Scheme.{u}} [IsNoetherian Y] (δ : DimensionFunction Y)
  (i : U ⟶ Y) (j : V ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
  (h : Set.range i.base = (Set.range j.base)ᶜ) (n : ℤ)

/-- The actual component quotient using Noetherianity inherited from the ambient scheme. -/
abbrev Component :=
  letI := openImmersion_isNoetherian i
  RationalChowGroup (δ.comapOpenImmersion i) n

variable {A B C : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C]

include h in
/-- Every linear realization, even without a target splitting, is determined
by its composites with the two closed pushforwards. -/
theorem map_reconstruct [IsClosedImmersion i] [IsClosedImmersion j]
    (L : RationalChowGroup δ n →ₗ[ℚ] C) (z : RationalChowGroup δ n) :
    L (rationalChowProjector δ i n z) + L (rationalChowProjector δ j n z) = L z := by
  rw [← map_add]
  exact congrArg L (LinearMap.congr_fun (rationalChowProjector_add δ i j h n) z)

variable (e : C ≃ₗ[ℚ] A × B)
  (a : Component δ i n →ₗ[ℚ] A) (b : Component δ j n →ₗ[ℚ] B)

/-- Assemble supplied component cycle classes through an independent target splitting. -/
def glue : RationalChowGroup δ n →ₗ[ℚ] C :=
  e.symm.toLinearMap.comp ((a.prodMap b).comp (rationalChowEquiv δ i j h n).toLinearMap)

theorem glue_restrict (z : RationalChowGroup δ n) :
    e (glue δ i j h n e a b z) =
      (a (rationalChowOpenRestriction δ i n z), b (rationalChowOpenRestriction δ j n z)) :=
  e.apply_symm_apply _

/-- To compare an independently constructed map it suffices to check both restrictions. -/
theorem glue_unique (L : RationalChowGroup δ n →ₗ[ℚ] C)
    (hi : ∀ z, (e (L z)).1 = a (rationalChowOpenRestriction δ i n z))
    (hj : ∀ z, (e (L z)).2 = b (rationalChowOpenRestriction δ j n z)) :
    L = glue δ i j h n e a b := by
  apply LinearMap.ext
  intro z
  apply e.injective
  rw [glue_restrict]
  exact Prod.ext (hi z) (hj z)

variable [IsClosedImmersion i] [IsClosedImmersion j]

theorem glue_push_left (x : Component δ i n) :
    glue δ i j h n e a b (rationalChowPush δ i n x) = e.symm (a x, 0) := by
  apply e.injective
  have hx : rationalChowOpenRestriction δ j n (rationalChowPush δ i n x) = 0 :=
    LinearMap.congr_fun (rationalChowRestriction_push_cross δ i j h n).2 x
  rw [glue_restrict, rationalChowRestriction_push_self, hx, map_zero, e.apply_symm_apply]

theorem glue_push_right (y : Component δ j n) :
    glue δ i j h n e a b (rationalChowPush δ j n y) = e.symm (0, b y) := by
  apply e.injective
  have hy : rationalChowOpenRestriction δ i n (rationalChowPush δ j n y) = 0 :=
    LinearMap.congr_fun (rationalChowRestriction_push_cross δ i j h n).1 y
  rw [glue_restrict, rationalChowRestriction_push_self, hy, map_zero, e.apply_symm_apply]

/-- Both Chow projectors act on the realized class by their corresponding
coordinate projectors. This applies to any map identified by `glue_unique`. -/
theorem glue_projectors (z : RationalChowGroup δ n) :
    let L := glue δ i j h n e a b
    L (rationalChowProjector δ i n z) = e.symm ((e (L z)).1, 0) ∧
    L (rationalChowProjector δ j n z) = e.symm (0, (e (L z)).2) := by
  dsimp only
  rw [glue_restrict]
  exact ⟨glue_push_left δ i j h n e a b _, glue_push_right δ i j h n e a b _⟩

end HodgeConjecture.ClopenChow

end
