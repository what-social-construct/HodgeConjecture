module

public import HodgeConjecture.Correspondence.GenericFiberDegree
public import HodgeConjecture.Cycles.GenericFiberGeometry
public import HodgeConjecture.Cycles.StalkIsoDivisor

/-!
# Principal relations on the generic fiber

The projection degree test is equivalent to weighted degree zero for
every rational function on every relevant generic fiber. The inverse
on function fields makes the reverse implication apply to all units.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GenericFiberDegree

open AlgebraicGeometry CategoryTheory SchemeCycles GraphProjectionDegree

universe u

variable {T X : Scheme.{u}}

/-- Weighted principal degree zero, using the actual structure map. -/
def PrincipalDegreeZero [IsIntegral T] [IsNoetherian T] (f : T ⟶ X) : Prop :=
  ∀ u : T.functionFieldˣ, degree f (principalDivisor T u) = 0

section Carrier

variable [IsIntegral X] [IsIntegral T] [IsNoetherian T] (f : T ⟶ X)
  [IsDominant f] [LocallyOfFiniteType f] [QuasiCompact f]

local notation "η" => genericPoint X

/-- Restriction of a principal cycle along the generic fiber inclusion. -/
theorem restrict_principal (u : T.functionFieldˣ) :
    restrict f (principalDivisor T u) =
      principalDivisor (f.fiber η)
        (Units.map (functionFieldMapOfDominant (f.fiberι η)).hom.toMonoidHom u) := by
  ext W
  rw [restrict_apply]
  have h := principalDivisor_apply_of_stalkIso (f.fiberι η)
    (genericFiber_stalkMap_isIso f) (ambientGenericPoint W) u
  rw [pointSupport_ambientGenericPoint] at h
  exact h.symm

theorem degree_principal_fiber (u : T.functionFieldˣ) :
    degree f (principalDivisor T u) =
      degree (f.fiberToSpecResidueField η) (principalDivisor (f.fiber η)
        (Units.map (functionFieldMapOfDominant (f.fiberι η)).hom.toMonoidHom u)) := by
  rw [← degree_restrict, restrict_principal]

theorem principal_iff_fiber :
    PrincipalDegreeZero f ↔ PrincipalDegreeZero (f.fiberToSpecResidueField η) := by
  constructor
  · intro h v
    let e := (asIso (functionFieldMapOfDominant (f.fiberι η))).commRingCatIsoToRingEquiv
    obtain ⟨u, rfl⟩ : ∃ u,
        Units.map (functionFieldMapOfDominant (f.fiberι η)).hom.toMonoidHom u = v :=
      ⟨Units.map e.symm.toMonoidHom v, Units.ext (e.apply_symm_apply _)⟩
    rw [← degree_principal_fiber]
    exact h u
  · intro h u
    rw [degree_principal_fiber]
    exact h _

end Carrier

section Projection

variable [IsIntegral X] [IsNoetherian T] (π : T ⟶ X)
  [LocallyOfFiniteType π] [QuasiCompact π] (δ : DimensionFunction T) (n : ℤ)

/-- Test every unit on every horizontal carrier's actual generic fiber. -/
def FiberTest : Prop :=
  ∀ W : IntegralClosedSubscheme T, supportDegree δ W = n + 1 →
    ∀ [IsDominant (W.val.subschemeι ≫ π)],
    letI := W.property
    PrincipalDegreeZero ((W.val.subschemeι ≫ π).fiberToSpecResidueField (genericPoint X))

theorem killsPrincipal_iff_fiber :
    KillsPrincipal π δ n ↔ FiberTest π δ n := by
  rw [killsPrincipal_iff_dominant]
  constructor
  · intro h W hW hd
    let := W.property
    apply (principal_iff_fiber (W.val.subschemeι ≫ π)).mp
    intro u
    have he := h ⟨⟨W, hW⟩, u⟩ hd
    rw [degree_principal] at he
    exact he
  · intro h d hd
    let := d.1.val.property
    rw [degree_principal]
    exact (principal_iff_fiber (d.1.val.val.subschemeι ≫ π)).mpr
      (h d.1.val d.1.property) d.2

end Projection

end HodgeConjecture.GenericFiberDegree
