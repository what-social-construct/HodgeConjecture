module

public import HodgeConjecture.Correspondence.GenericFiberPrincipal
public import HodgeConjecture.Cycles.FinitePrincipalDivisor
public import HodgeConjecture.Cycles.FinitePushforwardComposition

/-!
# Transfer of the weighted degree test by finite maps

A finite dominant map to a curve satisfying the product formula
transfers that formula by the function-field norm.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GenericFiberDegree

open AlgebraicGeometry CategoryTheory SchemeCycles GraphProjectionDegree

universe u

variable {T Y X : Scheme.{u}}

/-- The projection weights respect finite pushforward, including supports
whose image in the final target fails to be dense. -/
theorem degree_finitePushforward [IsIntegral X] (g : T ⟶ Y) [IsFinite g] (p : Y ⟶ X)
    (z : Cycles T ℤ) :
    degree p (finitePushforward ℤ g z) = degree (g ≫ p) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | single W m =>
    have hv : value (g ≫ p) W =
        (finitePushforwardDegree g W : ℚ) * value p (imageSubscheme g W) := by
      have hi : IsDominant (W.val.subschemeι ≫ g ≫ p) ↔
          IsDominant ((imageSubscheme g W).val.subschemeι ≫ p) := by
        rw [dominant_iff, dominant_iff, ambientGenericPoint_imageSubscheme]
        rfl
      by_cases h : IsDominant (W.val.subschemeι ≫ g ≫ p)
      · rw [value_of_dominant _ _ h, value_of_dominant _ _ (hi.mp h),
          ambientGenericPoint_imageSubscheme, residueFieldDegree_comp,
          finitePushforwardDegree_eq_residueFieldDegree, Nat.cast_mul]
      · simp only [value, ite_eq_right h, ite_eq_right (mt hi.mpr h), mul_zero]
    rw [finitePushforward_single, map_smul, map_nsmul, fundamentalCycle, degree_single,
      degree_single, hv]
    simp only [Int.cast_one, one_mul, zsmul_eq_mul, nsmul_eq_mul]

theorem principal_of_finite [IsIntegral T] [IsIntegral Y] [IsNoetherian T] [IsNoetherian Y]
    (k : Type u) [Field k] (p : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (g : T ⟶ Y) [IsFinite g] [IsDominant g] (h : PrincipalDegreeZero p) :
    PrincipalDegreeZero (g ≫ p) := by
  intro u
  rw [← degree_finitePushforward, finitePushforward_principalDivisor k p g]
  exact h _

end HodgeConjecture.GenericFiberDegree
