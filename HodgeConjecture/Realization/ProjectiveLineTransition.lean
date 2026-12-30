module

public import HodgeConjecture.Realization.Etale.LineBoundaryExact
public import HodgeConjecture.Realization.DeRham.ProjectiveLineChern
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The same transition quotient for the two Chern constructions

The Čech quotient uses infinity minus zero. The étale cover uses zero
minus infinity. These give the same subgroup of changes of trivialization.
The comparison sends the class of a unit to its own clutching class.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ProjectiveLineTransition

open AlgebraicGeometry CategoryTheory Opposite EtaleCohomology EtaleLine EtaleTate
open ProjectiveLineDeRham

attribute [local instance] smallGrothendieck grothendieck

local notation "A" => affineUnits (CommRingCat.of (Polynomial ℂ))
local notation "B" => affineUnits (CommRingCat.of (LaurentPolynomial ℂ))

theorem restrict_zero (a : bigUnits.obj.obj (op Chart)) :
    B (bigUnits.obj.map (projectiveLinePuncturedChart ℂ).op a) =
      chartUnitMap ℂ (chartZeroRingMap ℂ) (A a) := by
  apply Additive.toMul.injective
  apply Units.ext
  exact affineUnits_specMap (CommRingCat.ofHom (Polynomial.toLaurent (R := ℂ))) a

theorem restrict_infinity (a : bigUnits.obj.obj (op Chart)) :
    B (bigUnits.obj.map (projectiveLineOverlapYInclusion ℂ).op a) =
      chartUnitMap ℂ (chartInfinityRingMap ℂ) (A a) := by
  apply Additive.toMul.injective
  apply Units.ext
  rw [projectiveLineOverlapYInclusion, op_comp, Functor.map_comp, AddCommGrpCat.comp_apply]
  exact (affineUnits_specMap
    (CommRingCat.ofHom (LaurentPolynomial.invert (R := ℂ)).toRingEquiv.toRingHom)
    (bigUnits.obj.map (projectiveLinePuncturedChart ℂ).op a)).trans
    (congrArg LaurentPolynomial.invert
      (affineUnits_specMap (CommRingCat.ofHom (Polynomial.toLaurent (R := ℂ))) a))

/-- The minus sign affects the coboundary, leaving the transition unchanged. -/
theorem chartCoboundary_eq (x y : bigUnits.obj.obj (op Chart)) :
    chartCoboundary ℂ (A x, A y) =
      -B (bigUnits.obj.map (projectiveLinePuncturedChart ℂ).op x -
        bigUnits.obj.map (projectiveLineOverlapYInclusion ℂ).op y) := by
  rw [map_sub, restrict_zero, restrict_infinity, neg_sub]
  rfl

/-- Clutch the actual Laurent unit on the overlap. -/
def clutchUnit : Additive (LaurentPolynomial ℂ)ˣ →+ H bigUnits 1 (projectiveLine ℂ) :=
  (EtaleLine.boundary bigUnits).comp (B).symm.toAddMonoidHom

theorem clutchUnit_apply (u : Additive (LaurentPolynomial ℂ)ˣ) :
    clutchUnit u = EtaleLine.boundary bigUnits ((B).symm u) := rfl

theorem clutchUnit_surjective : Function.Surjective clutchUnit :=
  units_boundary_surjective.comp (B).symm.surjective

theorem ker_clutchUnit : clutchUnit.ker = (chartCoboundary ℂ).range := by
  apply le_antisymm
  · intro u hu
    obtain ⟨x, y, h⟩ := boundary_zero bigUnits ((B).symm u) hu
    have hn : -u ∈ (chartCoboundary ℂ).range :=
      ⟨(A x, A y), by rw [chartCoboundary_eq, h, AddEquiv.apply_symm_apply]⟩
    simpa only [neg_neg] using (chartCoboundary ℂ).range.neg_mem hn
  · rintro _ ⟨⟨x, y⟩, rfl⟩
    obtain ⟨a, rfl⟩ := (A).surjective x
    obtain ⟨b, rfl⟩ := (A).surjective y
    rw [AddMonoidHom.mem_ker, chartCoboundary_eq, map_neg, clutchUnit_apply,
      AddEquiv.symm_apply_apply, boundary_difference, neg_zero]

/-- The two-chart transition quotient computes H¹ of the étale units on ℙ¹. -/
def clutchEquiv : TransitionPicard ℂ ≃+ H bigUnits 1 (projectiveLine ℂ) :=
  (QuotientAddGroup.quotientAddEquivOfEq ker_clutchUnit.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective clutchUnit clutchUnit_surjective)

theorem clutchEquiv_transitionClass (u : Additive (LaurentPolynomial ℂ)ˣ) :
    clutchEquiv (transitionClass ℂ u) = EtaleLine.boundary bigUnits ((B).symm u) := rfl

/-- In the small-site formulation the target is ordinary sheaf cohomology. -/
def smallClutchEquiv :
    TransitionPicard ℂ ≃+ Sheaf.H.{1} (smallUnits (projectiveLine ℂ)) 1 :=
  clutchEquiv.trans (unitsEquiv _)

end HodgeConjecture.ProjectiveLineTransition
