module

public import HodgeConjecture.Realization.DeRham.AnalyticScalarNaturality
public import HodgeConjecture.Realization.DeRham.AnalyticComplexSingularComparison
public import HodgeConjecture.Realization.DeRham.ConstantCohomologyScalars
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rational projections on complex cohomology

A rational functional on the coefficient field induces a map on ordinary
cohomology of the constant sheaves. Naturality of derived scalar restriction
computes this map on every complex multiple of a rational class.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory TopologicalSpace
open scoped TensorProduct Manifold ContDiff

namespace HodgeConjecture

namespace SheafCohomology.ScalarRestriction

open SheafHypercohomology

attribute [local instance] HasDerivedCategory.standard

local notation "ρ" => algebraMap ℚ ℂ

/-- Apply a rational functional to the restricted coefficient module. -/
def coefficientProjection (φ : ℂ →ₗ[ℚ] ℚ) :
    (ModuleCat.restrictScalars ρ).obj (ModuleCat.of ℂ ℂ) ⟶ ModuleCat.of ℚ ℚ :=
  ModuleCat.ofHom (X := (ModuleCat.restrictScalars ρ).obj (ModuleCat.of ℂ ℂ))
    (Y := ModuleCat.of ℚ ℚ)
    { toFun := φ
      map_add' := φ.map_add
      map_smul' := fun a x ↦ by
        change φ (ρ a * (show ℂ from x)) = a • φ x
        rw [← Algebra.smul_def, map_smul] }

theorem coefficientProjection_comp (φ : ℂ →ₗ[ℚ] ℚ) (c : ℂ) :
    coefficientModuleMap ρ ≫ (ModuleCat.restrictScalars ρ).map (c • 𝟙 (ModuleCat.of ℂ ℂ)) ≫
      coefficientProjection φ = φ c • 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change φ (c * ρ a) = φ c * (show ℚ from a)
  rw [mul_comm c, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

variable (X : TopCat.{0}) (n : ℕ)

abbrev constantComplex :=
  CategoryTheory.constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ)

abbrev constantRational :=
  CategoryTheory.constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ)

/-- Apply the same functional to the original constant coefficient sheaves. -/
def sheafProjection (φ : ℂ →ₗ[ℚ] ℚ) :
    (sheaves ρ X).obj (ConstantLift.sheaf ℂ X) ⟶ ConstantLift.sheaf ℚ X :=
  (constantIso ρ X).hom ≫ (constantRational X).map (coefficientProjection φ)

theorem sheafProjection_comp (φ : ℂ →ₗ[ℚ] ℚ) (c : ℂ) :
    constantMap ρ X ≫ (sheaves ρ X).map ((constantComplex X).map (c • 𝟙 (ModuleCat.of ℂ ℂ))) ≫
      sheafProjection X φ = (constantRational X).map (φ c • 𝟙 (ModuleCat.of ℚ ℚ)) := by
  let m := c • 𝟙 (ModuleCat.of ℂ ℂ)
  have h := (constantCommuteCompose (Opens.grothendieckTopology X)
    (ModuleCat.restrictScalars ρ)).hom.naturality m
  change (sheaves ρ X).map ((constantComplex X).map m) ≫ (constantIso ρ X).hom =
    (constantIso ρ X).hom ≫ (constantRational X).map ((ModuleCat.restrictScalars ρ).map m) at h
  rw [← coefficientProjection_comp φ c, Functor.map_comp, Functor.map_comp]
  unfold constantMap sheafProjection
  rw [Category.assoc, ← Category.assoc ((sheaves ρ X).map _), h,
    Category.assoc, Iso.inv_hom_id_assoc]

/-- The projection on actual cohomology of the constant sheaves. -/
def derivedProjection (φ : ℂ →ₗ[ℚ] ℚ) :
    (ModuleCat.restrictScalars ρ).obj
        (((globalSections ℂ X).rightDerived n).obj (ConstantLift.sheaf ℂ X)) ⟶
      ((globalSections ℚ X).rightDerived n).obj (ConstantLift.sheaf ℚ X) :=
  (cohomologyIso ρ X (ConstantLift.sheaf ℂ X) n).inv ≫
    ((globalSections ℚ X).rightDerived n).map (sheafProjection X φ)

theorem derivedProjection_comp (φ : ℂ →ₗ[ℚ] ℚ) (c : ℂ) :
    constantCohomologyMap ρ X n ≫ (ModuleCat.restrictScalars ρ).map
        (((globalSections ℂ X).rightDerived n).map ((constantComplex X).map (c • 𝟙 (ModuleCat.of ℂ ℂ)))) ≫
      derivedProjection X n φ =
    ((globalSections ℚ X).rightDerived n).map ((constantRational X).map (φ c • 𝟙 (ModuleCat.of ℚ ℚ))) := by
  have h := cohomologyIso_hom_naturality ρ X ((constantComplex X).map (c • 𝟙 (ModuleCat.of ℂ ℂ))) n
  rw [← sheafProjection_comp X φ c, Functor.map_comp, Functor.map_comp]
  unfold constantCohomologyMap derivedProjection
  rw [Category.assoc, ← Category.assoc (cohomologyIso _ _ _ _).hom, ← h,
    Category.assoc, Iso.hom_inv_id_assoc]

end SheafCohomology.ScalarRestriction

namespace AnalyticBettiComparison

/-- Projection to every coefficient along a basis of ℂ detects every tensor.
This uses no finiteness of ℂ over ℚ or of the original Betti group. -/
theorem injective_of_coefficient_projections
    {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℂ W]
    (F : ℂ ⊗[ℚ] V →ₗ[ℂ] W)
    (projections : ∀ φ : ℂ →ₗ[ℚ] ℚ, ∃ p : W →+ V,
      ∀ (c : ℂ) (x : V), p (F (c ⊗ₜ[ℚ] x)) = φ c • x) :
    Function.Injective F := by
  let b := Module.Free.chooseBasis ℚ ℂ
  let d := Module.Free.chooseBasis ℚ V
  intro x y hxy
  apply (b.tensorProduct d).repr.injective
  ext ⟨i, j⟩
  obtain ⟨p, hp⟩ := projections (b.coord i)
  have eq (z : ℂ ⊗[ℚ] V) :
      (b.tensorProduct d).repr z (i, j) = d.repr (p (F z)) j := by
    induction z using TensorProduct.inductionOn with
    | tmul c v => simp [hp, Module.Basis.coord_apply, smul_eq_mul, mul_comm]
    | add z z' hz hz' => simp [hz, hz']
  rw [eq, eq, hxy]

open SheafCohomology.ScalarRestriction

variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [StronglyLocallyContractibleSpace M]
  [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]

attribute [local instance] HasDerivedCategory.standard

set_option maxRecDepth 2400 in
/-- The original comparison is injective on the entire complexification.
Rational coefficient projections recover each tensor coordinate. -/
theorem complexComparison_injective (n : ℕ) :
    Function.Injective (complexComparison E M n) := by
  apply injective_of_coefficient_projections
  intro φ
  let X := TopCat.of M
  let U := ModuleCat.restrictScalars (algebraMap ℚ ℂ)
  let u := SingularCochains.cohomologyIsoConstantSheafDerived X n
  let v := HolomorphicAtlas.constantSheafDerivedIso E M n
  let a := constantCohomologyMap (algebraMap ℚ ℂ) X n
  let b := derivedProjection X n φ
  let p := U.map v.inv ≫ b ≫ u.inv
  refine ⟨p.hom.toAddMonoidHom, ?_⟩
  intro c x
  have h := derivedProjection_comp X n φ c
  unfold constantComplex constantRational at h
  rw [constantCohomology_map_smul_id, constantCohomology_map_smul_id] at h
  let V := ((SheafHypercohomology.globalSections ℂ X).rightDerived n).obj
    (SheafCohomology.ConstantLift.sheaf ℂ X)
  have hc : b (c • (show V from a (u.hom x))) = φ c • u.hom x := by
    exact ConcreteCategory.congr_hom h (u.hom x)
  change p (complexComparison E M n (c ⊗ₜ[ℚ] x)) = φ c • x
  let W := SheafHypercohomology.hypercohomology ℂ X (HolomorphicAtlas.complex E M) (n : ℤ)
  have hr : (show W from rationalComparison E M n x) = v.hom (a (u.hom x)) := rfl
  have hp (y : W) : p y = u.inv (b (v.inv y)) := rfl
  rw [complexComparison_tmul, hp, hr]
  rw [map_smul, Iso.hom_inv_id_apply, hc, map_smul, Iso.hom_inv_id_apply]

/-- In finite Betti dimension the independent complex-cochain comparison
fixes the dimensions on both sides, hence injectivity gives bijectivity. -/
theorem complexComparison_bijective (n : ℕ)
    [FiniteDimensional ℚ (SingularCochains.Cohomology (TopCat.of M) n)] :
    Function.Bijective (complexComparison E M n) := by
  have hiso := cochainHolomorphicComparison_isIso E M n
  let e := (asIso (cochainHolomorphicComparison E M n)).toLinearEquiv
  have hfin : FiniteDimensional ℂ (RationalComplexification.Space
      (SingularCochains.Cohomology (TopCat.of M) n)) := by infer_instance
  have htar := e.finiteDimensional
  have h := complexComparison_injective E M n
  exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.finrank_eq).mp h⟩

end AnalyticBettiComparison

end HodgeConjecture

namespace AlgebraicGeometry.Scheme.ComplexPoints

open HodgeConjecture

variable {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)} (d : ℕ) [SmoothOfRelativeDimension d f]
  [T2Space (ComplexPoints f)]
  [SecondCountableTopology (ComplexPoints f)]

/-- The geometric comparison is injective on all complex Betti vectors. -/
theorem holomorphicBettiComparison_injective (n : ℕ) :
    Function.Injective (holomorphicBettiComparison (x := f) d n) := by
  have : LocallyCompactSpace (ComplexPoints f) := ChartedSpace.locallyCompactSpace (Fin d → ℂ) _
  let : StronglyLocallyContractibleSpace (ComplexPoints f) := stronglyLocallyContractibleSpace d
  exact AnalyticBettiComparison.complexComparison_injective (Fin d → ℂ) (ComplexPoints f) n

/-- The original geometric comparison is an isomorphism in every degree
of finite rational Betti dimension. -/
theorem holomorphicBettiComparison_bijective (n : ℕ)
    [FiniteDimensional ℚ (SchemeBetti.Cohomology f n)] :
    Function.Bijective (holomorphicBettiComparison (x := f) d n) := by
  have : LocallyCompactSpace (ComplexPoints f) := ChartedSpace.locallyCompactSpace (Fin d → ℂ) _
  let : StronglyLocallyContractibleSpace (ComplexPoints f) := stronglyLocallyContractibleSpace d
  exact AnalyticBettiComparison.complexComparison_bijective (Fin d → ℂ) (ComplexPoints f) n

end AlgebraicGeometry.Scheme.ComplexPoints
