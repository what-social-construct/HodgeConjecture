module

public import HodgeConjecture.Correspondence.GenericFiberDegree
public import HodgeConjecture.Cycles.ProjectiveLinePrincipalDegreeZero
public import HodgeConjecture.Cycles.ProjectiveLineResidueWeights

/-!
# Residue-weighted principal degree on the projective line

The projection degree over a field sums the local orders with their actual
residue degrees. On the projective line the finite weights are polynomial
degrees and the weight at infinity is one. This gives degree zero over an
arbitrary field, in particular over the residue field of a generic point.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GenericFiberDegree

open AlgebraicGeometry CategoryTheory SchemeCycles ProjectiveLineCycles
open SchemeCycles.ProjectiveLineDegree hiding infinityDivisorPoint
open scoped Classical

universe u

section Field

variable {k : Type u} [Field k] {T : Scheme.{u}} (f : T ⟶ Spec (.of k))

/-- The projection degree over a field is the integral residue-weighted sum
of the coefficients, viewed in the rational target of the projection test. -/
theorem degree_eq_weighted_sum (c : Cycles T ℤ) :
    degree f c =
      (c.sum (fun W a ↦ a * (residueFieldDegree f (ambientGenericPoint W) : ℤ)) : ℤ) := by
  conv_lhs => rw [← Finsupp.sum_single c, map_finsuppSum]
  simp only [Finsupp.sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  have hd := (dominant_iff f W).mpr (Subsingleton.elim _ _)
  rw [degree_single, value_of_dominant f W hd, Int.cast_mul, Int.cast_natCast]

/-- For an integral scheme over a field the degree of a principal divisor
is the sum of the residue-weighted orders at its codimension-one points. -/
theorem degree_principal_eq_finsum [IsIntegral T] [IsLocallyNoetherian T] [CompactSpace T]
    (g : T.functionFieldˣ) :
    degree f (principalDivisor T g) =
      ((∑ᶠ x : DivisorPoint T, divisorOrder T x g * (residueFieldDegree f x.val : ℤ)) : ℤ) := by
  let a : PrimeDivisor T →₀ ℤ := Finsupp.ofSupportFinite
    (fun Z ↦ primeDivisorOrder T Z g) (finite_primeDivisorOrder_support T g)
  let w := fun Z : PrimeDivisor T ↦
    primeDivisorOrder T Z g * (residueFieldDegree f (ambientGenericPoint Z.val) : ℤ)
  have hs : Function.support w ⊆ (a.support : Set (PrimeDivisor T)) := by
    intro Z hZ
    exact Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hZ)
  rw [degree_eq_weighted_sum, principalDivisor, Finsupp.sum_embDomain]
  congr 1
  refine (finsum_eq_finsetSum_of_support_subset w hs).symm.trans ?_
  rw [← finsum_comp_equiv (divisorPointEquivPrimeDivisor T) (f := w)]
  apply finsum_congr
  intro x
  simp only [w, primeDivisorOrder_pointSupport, divisorPointEquivPrimeDivisor_val,
    ambientGenericPoint_pointSupport]

end Field

variable (k : Type u) [Field k]

local notation "π" => (projectiveLine k ↘ Spec (CommRingCat.of k))

/-- The finite-chart contribution to the geometric degree is the weighted
polynomial factor sum in the arithmetic product formula. -/
theorem projectiveLine_weighted_chart (u : (projectiveLine k).functionFieldˣ) :
    (∑ᶠ x : DivisorPoint (Spec (.of (Polynomial k))),
      divisorOrder (projectiveLine k) (chartDivisorPointEmbedding k x) u *
        (residueFieldDegree π (chartDivisorPointEmbedding k x).val : ℤ)) =
      ∑ᶠ p : Polynomial k,
        finiteOrder p (projectiveLineFunctionFieldEquiv k (u : (projectiveLine k).functionField)) *
          (p.natDegree : ℤ) := by
  let g := projectiveLineFunctionFieldEquiv k (u : (projectiveLine k).functionField)
  calc
    _ = ∑ᶠ p : MonicIrreducibles k, finiteOrder p.val g * (p.val.natDegree : ℤ) := by
      rw [← finsum_comp_equiv (polynomialDivisorPointEquiv k).symm]
      apply finsum_congr
      intro p
      rw [residueFieldDegree_finiteDivisorPoint, polynomialDivisorPointEquiv_symm]
      exact congrArg (· * (p.val.natDegree : ℤ))
        (finiteDivisorPoint_order k p.property.2 p.property.1 u)
    _ = _ := by
      refine finsum_monicIrreducibles_of_zero_outside k
        (fun p ↦ finiteOrder p g * (p.natDegree : ℤ)) ?_
      intro p hp
      by_contra h
      exact hp (finiteOrder_ne_zero_imp_monic_irreducible k (left_ne_zero_of_mul h))

/-- The principal divisor of every nonzero rational function on the projective
line has residue-weighted degree zero over the original base field. -/
theorem projectiveLine_principal_degree (u : (projectiveLine k).functionFieldˣ) :
    degree π (principalDivisor (projectiveLine k) u) = 0 := by
  have hs : Function.HasFiniteSupport (fun x : DivisorPoint (projectiveLine k) ↦
      divisorOrder (projectiveLine k) x u * (residueFieldDegree π x.val : ℤ)) :=
    (finite_divisorOrder_support (projectiveLine k) u).subset
      (fun _ hx ↦ left_ne_zero_of_mul hx)
  rw [degree_principal_eq_finsum, finsum_divisorPoints k _ hs,
    projectiveLine_weighted_chart, residueFieldDegree_infinityDivisorPoint, Nat.cast_one, mul_one,
    divisorOrder_infinity_eq_infinityOrder, principalDegree_eq_zero, Int.cast_zero]
  exact (map_ne_zero_iff _ (projectiveLineFunctionFieldEquiv k).injective).mpr u.ne_zero

end HodgeConjecture.GenericFiberDegree
