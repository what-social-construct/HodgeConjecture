module

public import HodgeConjecture.Realization.GeometricHodgeStatement
public import HodgeConjecture.Realization.TopDimensionalCycleClass
public import HodgeConjecture.Cycles.IntegralCodimension
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# The codimension-zero Betti cycle map on a smooth complex scheme

Each scheme point admits a generalization of degree exactly the smooth
relative dimension. Étale coordinates lift the generic point of affine
space and induce algebraic residue-field extensions. This matches the
grading of the normalized component class with the signed Chow index
of the geometric Hodge statement.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GeometricHodge

open AlgebraicGeometry CategoryTheory SchemeCycles TopDimensionalCycleClass

variable {X Y : Scheme.{0}}

/-- An étale chart preserves the structural residue-field degree at each point. -/
theorem degree_etale (p : Y ⟶ Spec (.of ℂ)) [LocallyOfFiniteType p]
    (g : X ⟶ Y) [Etale g] (x : X) :
    DimensionFunction.ofLocallyOfFiniteType ℂ X (g ≫ p) x =
      DimensionFunction.ofLocallyOfFiniteType ℂ Y p (g.base x) := by
  let _ := residueFieldBaseAlgebra ℂ p (g.base x)
  let _ := residueFieldBaseAlgebra ℂ (g ≫ p) x
  let _ : Algebra (Y.residueField (g.base x)) (X.residueField x) :=
    (g.residueFieldMap x).hom.toAlgebra
  have : IsScalarTower ℂ (Y.residueField (g.base x)) (X.residueField x) :=
    IsScalarTower.of_algebraMap_eq' (residueFieldBaseMap_comp ℂ p g x).symm
  have : Algebra.IsSeparable (Y.residueField (g.base x)) (X.residueField x) :=
    inferInstance
  have h : Algebra.trdeg ℂ (Y.residueField (g.base x)) = Algebra.trdeg ℂ (X.residueField x) := by
    simpa only [trdeg_eq_zero, add_zero] using
      (trdeg_add_eq (A := X.residueField x) ℂ (Y.residueField (g.base x)))
  rw [DimensionFunction.ofLocallyOfFiniteType_apply, DimensionFunction.ofLocallyOfFiniteType_apply, h]

local instance (d : ℕ) : LocallyOfFiniteType
    (AffineComplexPoints.structureMorphism (MvPolynomial (Fin d) ℂ)) := by
  let _ := SmoothOfRelativeDimension.smooth (n := d)
    (f := AffineComplexPoints.structureMorphism (MvPolynomial (Fin d) ℂ))
  infer_instance

private theorem polynomial_generic_degree (d : ℕ) :
    DimensionFunction.ofLocallyOfFiniteType ℂ _
      (AffineComplexPoints.structureMorphism (MvPolynomial (Fin d) ℂ))
      (genericPoint (Spec (.of (MvPolynomial (Fin d) ℂ)))) = d := by
  let p := AffineComplexPoints.structureMorphism (MvPolynomial (Fin d) ℂ)
  let η := genericPoint (Spec (.of (MvPolynomial (Fin d) ℂ)))
  have h := integral_topologicalKrullDim_eq_ofLocallyOfFiniteType ℂ _ p
  have h' : topologicalKrullDim (Spec (.of (MvPolynomial (Fin d) ℂ))) = (d : WithBot ℕ∞) := by
    change topologicalKrullDim (PrimeSpectrum (MvPolynomial (Fin d) ℂ)) = _
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, mvPolynomial_ringKrullDim_eq_card ℂ]
  have e : (DimensionFunction.ofLocallyOfFiniteType ℂ _ p η).toNat = d :=
    by exact_mod_cast h.symm.trans h'
  have hn := DimensionFunction.ofLocallyOfFiniteType_nonneg ℂ _ p η
  change DimensionFunction.ofLocallyOfFiniteType ℂ _ p η = d
  omega

variable (f : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType f] (d : ℕ)
  [SmoothOfRelativeDimension d f]

/-- A coordinate chart around a closed specialization also covers the original point. -/
theorem exists_etaleChart (x : X) :
    ∃ (V : X.Opens) (hV : IsAffineOpen V)
      (g : Spec Γ(X, V) ⟶ Spec (.of (MvPolynomial (Fin d) ℂ))),
      x ∈ V ∧ Etale g ∧ g ≫ AffineComplexPoints.structureMorphism
        (MvPolynomial (Fin d) ℂ) = hV.fromSpec ≫ f := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨y, hy, hc⟩ := nonempty_inter_closedPoints
    (Set.singleton_nonempty x).closure isClosed_closure.isLocallyClosed
  let q : Scheme.ComplexPoints f := ⟨pointOfClosedPoint f y hc, pointOfClosedPoint_comp f y hc⟩
  obtain ⟨V, hV, g, hq, hg, he⟩ := Scheme.ComplexPoints.exists_etaleCoordinates d q
  obtain ⟨t⟩ : Nonempty (Spec (.of ℂ)) := inferInstance
  have hyV : pointOfClosedPoint f y hc t ∈ V := (Scheme.ComplexPoints.mem_iff t).mp hq
  rw [pointOfClosedPoint_apply] at hyV
  exact ⟨V, hV, g, (specializes_iff_mem_closure.mpr hy).mem_open V.isOpen hyV, hg, he⟩

/-- Every point has a generalization of degree exactly the smooth dimension. -/
theorem exists_generalization_degree (x : X) :
    ∃ y : X, x ≤ y ∧ DimensionFunction.ofLocallyOfFiniteType ℂ X f y = d := by
  obtain ⟨V, hV, g, hx, hg, _⟩ := exists_etaleChart f d x
  have hmem : x ∈ Set.range hV.fromSpec := hV.range_fromSpec.symm ▸ hx
  obtain ⟨a, rfl⟩ := hmem
  obtain ⟨b, hba, hb⟩ := Flat.generalizingMap g (genericPoint_specializes (g a))
  refine ⟨hV.fromSpec b, Scheme.le_iff_specializes.mpr (hba.map hV.fromSpec.continuous), ?_⟩
  rw [← DimensionFunction.ofLocallyOfFiniteType_apply_of_isOpenImmersion ℂ f hV.fromSpec b]
  have h := degree_etale (AffineComplexPoints.structureMorphism (MvPolynomial (Fin d) ℂ)) g b
  rw [hb, polynomial_generic_degree, DimensionFunction.ofLocallyOfFiniteType_eq_pointHeight] at h
  rwa [DimensionFunction.ofLocallyOfFiniteType_eq_pointHeight]

theorem degree_le_smooth (x : X) :
    DimensionFunction.ofLocallyOfFiniteType ℂ X f x ≤ d := by
  obtain ⟨y, hxy, hy⟩ := exists_generalization_degree f d x
  by_cases hyx : y ≤ x
  · rw [((Scheme.le_iff_specializes.mp hyx).antisymm (Scheme.le_iff_specializes.mp hxy)).eq, hy]
  · exact ((DimensionFunction.ofLocallyOfFiniteType ℂ X f).strictMono
      (lt_of_le_not_ge hxy hyx)).le.trans_eq hy

theorem generic_degree_smooth [IrreducibleSpace X] :
    DimensionFunction.ofLocallyOfFiniteType ℂ X f (genericPoint X) = d := by
  obtain ⟨y, _, hy⟩ := exists_generalization_degree f d (genericPoint X)
  exact (degree_le_smooth f d _).antisymm (hy ▸ generic_bound _ y)


variable [IsNoetherian X]

/-- A normalized map exists for all schemes whose top components are path stable. -/
def cycleZeroOfPathStable (hs : PathStable f (DimensionFunction.ofLocallyOfFiniteType ℂ X f) d) :
    Chow f d 0 →ₗ[ℚ] Betti f 0 :=
  cycleClass f _ _ (degree_le_smooth f d) hs

theorem cycleZeroOfPathStable_normalized
    (hs : PathStable f (DimensionFunction.ofLocallyOfFiniteType ℂ X f) d) :
    Normalized f (DimensionFunction.ofLocallyOfFiniteType ℂ X f) d (cycleZeroOfPathStable f d hs) :=
  normalized _ _ _ (degree_le_smooth f d) hs

section Irreducible

variable [IrreducibleSpace X]

/-- The codimension-zero cycle map for an irreducible smooth complex scheme. -/
def cycleZero : Chow f d 0 →ₗ[ℚ] Betti f 0 :=
  cycleZeroOfPathStable f d (by
    rw [← generic_degree_smooth f d]
    exact pathStable_generic f _)

theorem cycleZero_normalized :
    Normalized f (DimensionFunction.ofLocallyOfFiniteType ℂ X f) d (cycleZero f d) :=
  cycleZeroOfPathStable_normalized f d (by
    rw [← generic_degree_smooth f d]
    exact pathStable_generic f _)

theorem cycleZero_respectsSupports : OpenCycleClass.RespectsSupports f
    (DimensionFunction.ofLocallyOfFiniteType ℂ X f) d 0 (cycleZero f d) :=
  (cycleZero_normalized f d).respectsSupports

private theorem normalized_injective_of_generic
    (δ : DimensionFunction X) (n : ℤ) (hn : n = δ (genericPoint X))
    (L : RationalChowGroup δ n →ₗ[ℚ] SchemeBetti.Cohomology f 0)
    (hL : Normalized f δ n L) : Function.Injective L := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨y, _, hc⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := X))
    isClosed_univ.isLocallyClosed
  have : Nonempty (Scheme.ComplexPoints f) :=
    ⟨⟨pointOfClosedPoint f y hc, pointOfClosedPoint_comp f y hc⟩⟩
  subst n
  rw [hL.unique (normalized _ _ _ (generic_bound δ) (pathStable_generic f δ))]
  exact genericCycleClass_injective f δ

theorem cycleZero_injective : Function.Injective (cycleZero f d) :=
  normalized_injective_of_generic f _ d (generic_degree_smooth f d).symm _
    (cycleZero_normalized f d)

omit [LocallyOfFiniteType f] in
private theorem normalized_bijective_of_generic [PathConnectedSpace (Scheme.ComplexPoints f)]
    (δ : DimensionFunction X) (n : ℤ) (hn : n = δ (genericPoint X))
    (L : RationalChowGroup δ n →ₗ[ℚ] SchemeBetti.Cohomology f 0)
    (hL : Normalized f δ n L) : Function.Bijective L := by
  subst n
  rw [hL.unique (normalized _ _ _ (generic_bound δ) (pathStable_generic f δ))]
  exact genericCycleClass_bijective f δ

theorem cycleZero_bijective [PathConnectedSpace (Scheme.ComplexPoints f)] :
    Function.Bijective (cycleZero f d) :=
  normalized_bijective_of_generic f _ d (generic_degree_smooth f d).symm _
    (cycleZero_normalized f d)

theorem at_zero [PathConnectedSpace (Scheme.ComplexPoints f)] :
    At f d 0 (cycleZero f d) := fun α _ ↦ (cycleZero_bijective f d).surjective α

end Irreducible

end HodgeConjecture.GeometricHodge
