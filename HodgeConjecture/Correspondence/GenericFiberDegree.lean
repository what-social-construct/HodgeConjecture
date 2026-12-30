module

public import HodgeConjecture.Correspondence.GraphProjectionDegree
public import HodgeConjecture.Cycles.PointSupport
public import HodgeConjecture.Cycles.FiberResidueField
public import Mathlib.AlgebraicGeometry.Fiber

/-!
# Projection degree via the scheme-theoretic generic fiber

The reduced closure of a fiber support is determined by its ambient
generic point. Precisely the horizontal supports occur this way.
The two maps from the fiber square preserve the residue degrees.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GenericFiberDegree

open AlgebraicGeometry CategoryTheory SchemeCycles GraphProjectionDegree

universe u

variable {T X : Scheme.{u}} [IsIntegral X] (f : T ⟶ X)

local notation "η" => genericPoint X

theorem dominant_iff (W : IntegralClosedSubscheme T) :
    IsDominant (W.val.subschemeι ≫ f) ↔ f.base (ambientGenericPoint W) = η := by
  let := W.property
  constructor
  · intro h
    exact genericPoint_eq_of_isDominant (W.val.subschemeι ≫ f)
  · intro h
    rw [isDominant_iff, denseRange_iff_closure_range]
    apply Set.eq_univ_of_forall
    intro x
    exact (genericPoint_specializes x).mem_closed isClosed_closure
      (subset_closure ⟨genericPoint W.val.subscheme, h⟩)

/-- Reduced closure in the total space. -/
def spread : IntegralClosedSubscheme (f.fiber η) ↪ IntegralClosedSubscheme T where
  toFun W := pointSupport T ((f.fiberι η).base (ambientGenericPoint W))
  inj' := by
    intro W Z h
    apply (pointEquivIntegralClosedSubscheme (f.fiber η)).symm.injective
    apply (f.fiberι η).isEmbedding.injective
    exact (pointEquivIntegralClosedSubscheme T).injective h

@[simp]
theorem ambientGenericPoint_spread (W : IntegralClosedSubscheme (f.fiber η)) :
    ambientGenericPoint (spread f W) = (f.fiberι η).base (ambientGenericPoint W) :=
  ambientGenericPoint_pointSupport _ _

theorem mem_range_spread (W : IntegralClosedSubscheme T) :
    W ∈ Set.range (spread f) ↔ IsDominant (W.val.subschemeι ≫ f) := by
  rw [dominant_iff]
  constructor
  · rintro ⟨Z, rfl⟩
    rw [ambientGenericPoint_spread]
    exact (f.fiberHomeo η (ambientGenericPoint Z)).property
  · intro h
    have hm : ambientGenericPoint W ∈ Set.range (f.fiberι η) := by
      rw [f.range_fiberι]
      exact h
    obtain ⟨y, hy⟩ := hm
    refine ⟨pointSupport _ y, (pointEquivIntegralClosedSubscheme T).symm.injective ?_⟩
    change ambientGenericPoint (spread f (pointSupport _ y)) = ambientGenericPoint W
    rw [ambientGenericPoint_spread, ambientGenericPoint_pointSupport]
    exact hy

omit [IsIntegral X] in
theorem value_of_dominant (W : IntegralClosedSubscheme T)
    (h : IsDominant (W.val.subschemeι ≫ f)) :
    value f W = (residueFieldDegree f (ambientGenericPoint W) : ℚ) := by
  let := W.property
  simp only [value, ite_eq_left h, residueFieldDegree_comp_of_source_surjectiveOnStalks]
  rfl

theorem residue_degree (y : f.fiber η) :
    residueFieldDegree f ((f.fiberι η).base y) =
      residueFieldDegree (f.fiberToSpecResidueField η) y := by
  rw [← residueFieldDegree_comp_of_source_surjectiveOnStalks, f.fiber_fac,
    residueFieldDegree_comp_of_target_surjectiveOnStalks]

theorem value_spread (W : IntegralClosedSubscheme (f.fiber η)) :
    value f (spread f W) = value (f.fiberToSpecResidueField η) W := by
  have hd := (mem_range_spread f (spread f W)).mp ⟨W, rfl⟩
  have hs := (dominant_iff (f.fiberToSpecResidueField η) W).mpr (Subsingleton.elim _ _)
  rw [value_of_dominant f _ hd, ambientGenericPoint_spread, residue_degree,
    value_of_dominant _ _ hs]

/-- Keep each horizontal coefficient on its corresponding fiber support. -/
def restrict : Cycles T ℤ →ₗ[ℤ] Cycles (f.fiber η) ℤ :=
  Finsupp.lcomapDomain (spread f) (spread f).injective

@[simp]
theorem restrict_apply (z : Cycles T ℤ) (W : IntegralClosedSubscheme (f.fiber η)) :
    restrict f z W = z (spread f W) := rfl

/-- Integral cycle with the same rational weights as the projection test. -/
def degree : Cycles T ℤ →ₗ[ℤ] ℚ :=
  ((Finsupp.linearCombination ℚ (value f)).restrictScalars ℤ).comp
    (Finsupp.mapRange.linearMap (Int.castAddHom ℚ).toIntLinearMap)

omit [IsIntegral X] in
theorem degree_single (W : IntegralClosedSubscheme T) (m : ℤ) :
    degree f (Finsupp.single W m) = (m : ℚ) * value f W := by
  change Finsupp.linearCombination ℚ (value f)
    (Finsupp.mapRange (Int.castAddHom ℚ) (map_zero _) (Finsupp.single W m)) = _
  rw [Finsupp.mapRange_single, Finsupp.linearCombination_single]
  rfl

theorem degree_restrict (z : Cycles T ℤ) :
    degree (f.fiberToSpecResidueField η) (restrict f z) = degree f z := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | single W m =>
    by_cases h : W ∈ Set.range (spread f)
    · obtain ⟨Z, rfl⟩ := h
      have he : restrict f (Finsupp.single (spread f Z) m) = Finsupp.single Z m := by
        ext U
        simp only [restrict_apply, Finsupp.single_apply, (spread f).injective.eq_iff]
      rw [he, degree_single, degree_single, value_spread]
    · have he : restrict f (Finsupp.single W m) = 0 := by
        ext U
        exact Finsupp.single_eq_of_ne (show spread f U ≠ W from fun e ↦ h ⟨U, e⟩)
      have hn := mt (mem_range_spread f W).mpr h
      rw [he, map_zero, degree_single]
      simp only [value, ite_eq_right hn, mul_zero]

end HodgeConjecture.GenericFiberDegree
