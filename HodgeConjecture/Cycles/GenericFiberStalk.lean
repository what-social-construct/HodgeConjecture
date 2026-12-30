module

public import HodgeConjecture.Cycles.FunctionFieldResidue
public import HodgeConjecture.Cycles.StalkBaseChange
public import Mathlib.AlgebraicGeometry.Fiber

@[expose] public section

/-!
# Stalks on the generic fiber

Over an integral base the generic residue map is an isomorphism. Thus
the generic fiber inclusion is a flat preimmersion and preserves the
local ring at each of its points. The source can be arbitrary.
-/

set_option autoImplicit false

namespace HodgeConjecture.SchemeCycles

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

variable {T X : Scheme.{u}} [IsIntegral X] (f : T ⟶ X)

/-- The generic point of an integral scheme is flat over the scheme. -/
theorem flat_fromSpecResidueField_genericPoint (X : Scheme.{u}) [IsIntegral X] :
    Flat (X.fromSpecResidueField (genericPoint X)) := by
  have : IsIso (X.residue (genericPoint X)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (functionFieldResidueEquiv X).bijective
  have : Flat (X.fromSpecStalk (genericPoint X)) := flat_fromSpecStalk _ _
  unfold Scheme.fromSpecResidueField
  infer_instance

/-- The generic fiber inclusion is flat by base change. -/
theorem genericFiber_flat : Flat (f.fiberι (genericPoint X)) := by
  have := flat_fromSpecResidueField_genericPoint X
  change Flat (Limits.pullback.fst f (X.fromSpecResidueField (genericPoint X)))
  infer_instance

/-- Pullback from the total space induces an isomorphism on every generic fiber stalk. -/
theorem genericFiber_stalkMap_isIso (z : f.fiber (genericPoint X)) :
    IsIso ((f.fiberι (genericPoint X)).stalkMap z) := by
  have := genericFiber_flat f
  exact isIso_stalkMap_of_flat_isPreimmersion _ z

/-- The canonical local ring comparison at a point of the generic fiber. -/
def genericFiber_stalkIso (z : f.fiber (genericPoint X)) :
    T.presheaf.stalk (f.fiberι (genericPoint X) z) ≅
      (f.fiber (genericPoint X)).presheaf.stalk z := by
  have := genericFiber_stalkMap_isIso f z
  exact asIso ((f.fiberι (genericPoint X)).stalkMap z)

@[simp]
theorem genericFiber_stalkIso_hom (z : f.fiber (genericPoint X)) :
    (genericFiber_stalkIso f z).hom = (f.fiberι (genericPoint X)).stalkMap z := rfl

/-- The corresponding comparison of residue fields uses the actual residue field map. -/
def genericFiber_residueEquiv (z : f.fiber (genericPoint X)) :
    T.residueField (f.fiberι (genericPoint X) z) ≃+*
      (f.fiber (genericPoint X)).residueField z :=
  residueFieldEquivOfSurjectiveOnStalks (f.fiberι (genericPoint X)) z

@[simp]
theorem genericFiber_residueEquiv_apply (z : f.fiber (genericPoint X))
    (a : T.residueField (f.fiberι (genericPoint X) z)) :
    genericFiber_residueEquiv f z a = (f.fiberι (genericPoint X)).residueFieldMap z a := rfl

end

end HodgeConjecture.SchemeCycles
