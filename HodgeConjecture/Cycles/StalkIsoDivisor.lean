module

public import HodgeConjecture.Cycles.FinitePrincipalDivisor
public import HodgeConjecture.Cycles.FunctionFieldMap

@[expose] public section

/-!
# Principal coefficients under stalk isomorphisms

The generic stalk supplies the function-field isomorphism and each local
stalk supplies the order comparison. This applies to generic fiber inclusions
without requiring their images to be open.
-/

set_option autoImplicit false

namespace HodgeConjecture.SchemeCycles

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

variable {Y T : Scheme.{u}} [IsIntegral Y] [IsIntegral T]
  [IsLocallyNoetherian Y] [IsLocallyNoetherian T]

/-- A dominant map inducing stalk isomorphisms preserves principal coefficients
at every point, including the zero coefficients away from codimension one. -/
theorem principalDivisor_apply_of_stalkIso [CompactSpace Y] [CompactSpace T]
    (j : Y ⟶ T) [IsDominant j] (h : ∀ y, IsIso (j.stalkMap y))
    (y : Y) (u : T.functionFieldˣ) :
    principalDivisor Y (Units.map (functionFieldMapOfDominant j).hom.toMonoidHom u)
        (pointSupport Y y) =
      principalDivisor T u (pointSupport T (j.base y)) := by
  have := h y
  let e := (asIso (j.stalkMap y)).commRingCatIsoToRingEquiv
  by_cases hy : ringKrullDim (Y.presheaf.stalk y) = 1
  · let x : DivisorPoint Y := ⟨y, hy⟩
    let z : DivisorPoint T := ⟨j.base y, e.ringKrullDim.trans hy⟩
    rw [principalDivisor_apply_point Y _ x, principalDivisor_apply_point T u z]
    have : Ring.KrullDimLE 1 (Y.presheaf.stalk y) := divisorPoint_stalkKrullDimLE Y x
    have : Ring.KrullDimLE 1 (T.presheaf.stalk (j.base y)) := divisorPoint_stalkKrullDimLE T z
    have : IsIso (functionFieldMapOfDominant j) := by
      have := h (genericPoint Y)
      unfold functionFieldMapOfDominant
      infer_instance
    exact localOrder_ringEquiv e (asIso (functionFieldMapOfDominant j)).commRingCatIsoToRingEquiv
      (functionFieldMapOfDominant_algebraMap j y) u
  · have hY : supportCodimension (pointSupport Y y) ≠ 1 := by
      rwa [Ne, supportCodimension_eq_one_iff, ambientGenericPoint_pointSupport]
    have hT : supportCodimension (pointSupport T (j.base y)) ≠ 1 := by
      rwa [Ne, supportCodimension_eq_one_iff, ambientGenericPoint_pointSupport, e.ringKrullDim]
    rw [principalDivisor_apply_of_not_prime Y _ _ hY, principalDivisor_apply_of_not_prime T _ _ hT]

end

end HodgeConjecture.SchemeCycles
