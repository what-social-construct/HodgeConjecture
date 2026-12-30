module

public import HodgeConjecture.Cycles.FunctionFieldMap
public import HodgeConjecture.Cycles.GenericFiberStalk
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public section

/-!
# The generic fiber of a dominant morphism

The point over the generic point of the source is generic in the fiber.
Its inclusion into the source induces an isomorphism on function fields.
-/

set_option autoImplicit false

namespace HodgeConjecture.SchemeCycles

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

variable {T X : Scheme.{u}} (f : T ⟶ X)

set_option backward.isDefEq.respectTransparency.types false in
/-- Properness is preserved over each residue field. -/
instance fiberToSpecResidueField_isProper (x : X) [IsProper f] :
    IsProper (f.fiberToSpecResidueField x) :=
  MorphismProperty.pullback_snd _ _ inferInstance

set_option backward.isDefEq.respectTransparency.types false in
/-- Each fiber of a locally finite type morphism is locally of finite type over its field. -/
instance fiberToSpecResidueField_locallyOfFiniteType (x : X) [LocallyOfFiniteType f] :
    LocallyOfFiniteType (f.fiberToSpecResidueField x) :=
  MorphismProperty.pullback_snd _ _ inferInstance

/-- Finite type over the residue field makes the fiber Noetherian. -/
instance fiber_isNoetherian (x : X) [LocallyOfFiniteType f] [QuasiCompact f] :
    AlgebraicGeometry.IsNoetherian (f.fiber x) :=
  { __ := LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField x) }

section Irreducible

variable [IrreducibleSpace T] [IrreducibleSpace X] [IsDominant f]

/-- The generic point of the source lies in the image of the generic fiber. -/
theorem genericPoint_mem_range_genericFiberι :
    genericPoint T ∈ Set.range (f.fiberι (genericPoint X)) := by
  rw [f.range_fiberι]
  exact genericPoint_eq_of_isDominant f

/-- The generic fiber maps densely into the source. -/
instance genericFiberι_isDominant : IsDominant (f.fiberι (genericPoint X)) := by
  constructor
  intro t
  apply closure_mono (Set.singleton_subset_iff.mpr (genericPoint_mem_range_genericFiberι f))
  simp

/-- The generic fiber has a generic point inherited from the source. -/
instance genericFiber_irreducible : IrreducibleSpace (f.fiber (genericPoint X)) := by
  obtain ⟨z, hz⟩ := genericPoint_mem_range_genericFiberι f
  have h : IsGenericPoint z Set.univ := by
    rw [IsGenericPoint, (f.fiberι _).isEmbedding.closure_eq_preimage_closure_image,
      Set.image_singleton, hz, genericPoint_closure, Set.preimage_univ]
  exact (irreducibleSpace_def _).mpr h.isIrreducible

/-- The canonical generic point of the fiber maps to the generic point of the source. -/
theorem genericFiberι_genericPoint :
    f.fiberι (genericPoint X) (genericPoint (f.fiber (genericPoint X))) = genericPoint T :=
  genericPoint_eq_of_isDominant _

end Irreducible

variable [IsIntegral X]

/-- Reducedness passes to the generic fiber without a dominance hypothesis. -/
instance genericFiber_isReduced [AlgebraicGeometry.IsReduced T] :
    AlgebraicGeometry.IsReduced (f.fiber (genericPoint X)) := by
  have (z : f.fiber (genericPoint X)) :
      _root_.IsReduced ((f.fiber (genericPoint X)).presheaf.stalk z) := by
    let e := genericFiber_stalkIso f z
    exact isReduced_of_injective e.inv.hom e.symm.commRingCatIsoToRingEquiv.injective
  exact isReduced_of_isReduced_stalk _

variable [IsIntegral T] [IsDominant f]

/-- The generic fiber of a dominant morphism of integral schemes is integral. -/
instance genericFiber_isIntegral : IsIntegral (f.fiber (genericPoint X)) :=
  isIntegral_of_irreducibleSpace_of_isReduced _

/-- Restriction to the generic fiber preserves the actual function field. -/
instance genericFiberι_functionFieldMap_isIso :
    IsIso (functionFieldMapOfDominant (f.fiberι (genericPoint X))) := by
  have := genericFiber_stalkMap_isIso f (genericPoint (f.fiber (genericPoint X)))
  unfold functionFieldMapOfDominant
  infer_instance

end

end HodgeConjecture.SchemeCycles
