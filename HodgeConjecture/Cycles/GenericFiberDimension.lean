module

public import HodgeConjecture.Cycles.FiberResidueField
public import HodgeConjecture.Cycles.FieldSupportDimension
public import HodgeConjecture.Cycles.GenericFiberGeometry
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

/-!
# Dimension of the generic fiber

At a point of any scheme-theoretic fiber the tower of actual residue fields
adds the base point height to the fiber point height. Evaluating at the
generic point gives the dimension formula for a dominant morphism.
-/

set_option autoImplicit false

namespace HodgeConjecture.SchemeCycles

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

variable (k : Type u) [Field k] {T X : Scheme.{u}}
  (p : X ⟶ Spec (CommRingCat.of k)) (f : T ⟶ X)

/-- Transcendence degree splits over the base residue field. The relative term
uses the structural map of the actual fiber. -/
theorem fiber_residueField_trdeg_add (t : T) :
    letI := residueFieldBaseAlgebra k p (f.base t)
    letI := residueFieldBaseAlgebra k (f ≫ p) t
    letI : Algebra (X.residueField (f.base t)) ((f.fiber (f.base t)).residueField (f.asFiber t)) :=
      residueFieldBaseAlgebra (X.residueField (f.base t))
        (f.fiberToSpecResidueField (f.base t)) (f.asFiber t)
    Algebra.trdeg k (X.residueField (f.base t)) +
      Algebra.trdeg (X.residueField (f.base t)) ((f.fiber (f.base t)).residueField (f.asFiber t)) =
        Algebra.trdeg k (T.residueField t) := by
  let _ := residueFieldBaseAlgebra k p (f.base t)
  let _ := residueFieldBaseAlgebra k (f ≫ p) t
  let _ : Algebra (X.residueField (f.base t)) ((f.fiber (f.base t)).residueField (f.asFiber t)) :=
    residueFieldBaseAlgebra (X.residueField (f.base t))
      (f.fiberToSpecResidueField (f.base t)) (f.asFiber t)
  let _ : Algebra (X.residueField (f.base t)) (T.residueField t) :=
    (f.residueFieldMap t).hom.toAlgebra
  have : IsScalarTower k (X.residueField (f.base t)) (T.residueField t) :=
    IsScalarTower.of_algebraMap_eq' (residueFieldBaseMap_comp k p f t).symm
  rw [← (fiberResidueFieldAlgEquiv f t).trdeg_eq]
  exact trdeg_add_eq k (X.residueField (f.base t))

variable [LocallyOfFiniteType p] [LocallyOfFiniteType f]

include p

/-- The height in the source is the sum of the heights in the base and the fiber. -/
theorem fiber_point_height_add (x : X) (z : f.fiber x) :
    Order.height x + Order.height z = Order.height (f.fiberι x z) := by
  generalize ht : f.fiberι x z = t
  have hx : f t = x := by
    rw [← ht]
    exact (f.fiberHomeo x z).property
  subst x
  have hz := (f.fiberι (f.base t)).isEmbedding.injective (ht.trans (f.fiberι_asFiber t).symm)
  subst z
  have h := congrArg Cardinal.toNat (fiber_residueField_trdeg_add k p f t)
  have h' := (Cardinal.toNat_add (schemeResidueField_trdeg_lt_aleph0 k X p (f.base t))
    (schemeResidueField_trdeg_lt_aleph0 (X.residueField (f.base t)) (f.fiber (f.base t))
      (f.fiberToSpecResidueField (f.base t)) (f.asFiber t))).symm.trans h
  rw [point_height_eq_ofLocallyOfFiniteType k X p,
    point_height_eq_ofLocallyOfFiniteType (X.residueField (f.base t)) (f.fiber (f.base t))
      (f.fiberToSpecResidueField (f.base t)),
    point_height_eq_ofLocallyOfFiniteType k T (f ≫ p)]
  simp only [DimensionFunction.ofLocallyOfFiniteType_apply, Int.toNat_natCast, ← Nat.cast_add]
  exact congrArg (Nat.cast : ℕ → ℕ∞) h'

/-- For an integral dominant family locally of finite type over a field,
the base dimension plus the generic fiber dimension is the total dimension. -/
theorem genericFiber_dimension [IsIntegral T] [IsIntegral X] [IsDominant f] :
    topologicalKrullDim X + topologicalKrullDim (f.fiber (genericPoint X)) =
      topologicalKrullDim T := by
  rw [← genericPoint_height_eq_topologicalKrullDim X,
    ← genericPoint_height_eq_topologicalKrullDim (f.fiber (genericPoint X)),
    ← genericPoint_height_eq_topologicalKrullDim T, ← WithBot.coe_add,
    fiber_point_height_add k p f, genericFiberι_genericPoint]

end

end HodgeConjecture.SchemeCycles
