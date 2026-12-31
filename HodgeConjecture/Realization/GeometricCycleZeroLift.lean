module

public import HodgeConjecture.Realization.GeometricCycleZeroComponents

/-!
# Recovering codimension-zero cycles from evaluations

Choose one complex point per irreducible component. Evaluation there gives
the coefficient of its fundamental cycle. The resulting reconstruction is
a left inverse on the entire rational Chow group. It is a right inverse
when each component has path-connected complex points.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GeometricHodge

open AlgebraicGeometry CategoryTheory SchemeCycles OpenCycleClass TopologicalSpace

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType f]
  (d : ℕ) [SmoothOfRelativeDimension d f]

private theorem maximal_generic (a : genericPoints X) (b : X) (h : b ⤳ a.val) :
    b = a.val := by
  have hsub : closure {a.val} ⊆ closure {b} :=
    closure_minimal (Set.singleton_subset_iff.mpr h.mem_closure) isClosed_closure
  exact (h.antisymm (specializes_iff_mem_closure.mpr
    (a.property.2 isIrreducible_singleton.closure hsub (subset_closure rfl)))).eq

theorem component_degree (a : genericPoints X) :
    supportDegree (DimensionFunction.ofLocallyOfFiniteType ℂ X f) (pointSupport X a.val) = d := by
  obtain ⟨b, hab, hb⟩ := exists_generalization_degree f d a.val
  rw [supportDegree, ambientGenericPoint_pointSupport, ← maximal_generic a b
    (Scheme.le_iff_specializes.mp hab), hb]

private theorem exists_component (x : X) : ∃ a : genericPoints X, a.val ⤳ x := by
  let T : irreducibleComponents X :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents _⟩
  exact ⟨genericPoints.ofComponent T,
    (genericPoints.isGenericPoint_ofComponent T).specializes mem_irreducibleComponent⟩

private theorem top_support_component (W : IntegralClosedSubscheme X)
    (hW : supportDegree (DimensionFunction.ofLocallyOfFiniteType ℂ X f) W = d) :
    ∃ a : genericPoints X, W = pointSupport X a.val := by
  obtain ⟨a, ha⟩ := exists_component (ambientGenericPoint W)
  have he : a.val = ambientGenericPoint W := by
    by_cases h : ambientGenericPoint W ⤳ a.val
    · exact (ha.antisymm h).eq
    · have hlt := (DimensionFunction.ofLocallyOfFiniteType ℂ X f).strictMono
        (lt_of_le_not_ge (Scheme.le_iff_specializes.mpr ha)
          (fun hle ↦ h (Scheme.le_iff_specializes.mp hle)))
      rw [show DimensionFunction.ofLocallyOfFiniteType ℂ X f (ambientGenericPoint W) = d
        from hW] at hlt
      exact (hlt.not_ge (degree_le_smooth f d _)).elim
  exact ⟨a, by rw [he, pointSupport_ambientGenericPoint]⟩

/-- Complex points on the reduced closure of one generic point. -/
abbrev componentPoints (a : genericPoints X) :=
  complexSupport f (pointSupport X a.val)

omit [LocallyOfFiniteType f] in
theorem exists_component_of_point (x : Scheme.ComplexPoints f) :
    ∃ a : genericPoints X, x ∈ componentPoints f a := by
  obtain ⟨t⟩ : Nonempty (Spec (.of ℂ)) := inferInstance
  obtain ⟨a, ha⟩ := exists_component (x.hom.base t)
  exact ⟨a, t, by rw [pointSupport_support]; exact ha.mem_closure⟩

include d in
theorem component_unique {a b : genericPoints X} {x : Scheme.ComplexPoints f}
    (ha : x ∈ componentPoints f a) (hb : x ∈ componentPoints f b) : a = b := by
  obtain ⟨t, ht⟩ := ha
  obtain ⟨u, hu⟩ := hb
  have : Subsingleton (Spec (.of ℂ)) := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  rw [Subsingleton.elim u t] at hu
  rw [pointSupport_support] at ht hu
  change x.hom t ∈ closure ({a.val} : Set X) at ht
  change x.hom t ∈ closure ({b.val} : Set X) at hu
  rw [← specializes_iff_mem_closure] at ht hu
  obtain ⟨c, hc⟩ := smooth_dominator f d (x.hom.base t)
  exact Subtype.ext ((maximal_generic a c (hc _ ht)).symm.trans (maximal_generic b c (hc _ hu)))

theorem component_nonempty (a : genericPoints X) : (componentPoints f a).Nonempty := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨y, hy, hc⟩ := nonempty_inter_closedPoints
    (Set.singleton_nonempty a.val).closure isClosed_closure.isLocallyClosed
  let q : Scheme.ComplexPoints f := ⟨pointOfClosedPoint f y hc, pointOfClosedPoint_comp f y hc⟩
  obtain ⟨t⟩ : Nonempty (Spec (.of ℂ)) := inferInstance
  refine ⟨q, t, ?_⟩
  change pointOfClosedPoint f y hc t ∈ (pointSupport X a.val).val.support
  rw [pointOfClosedPoint_apply, pointSupport_support]
  exact hy

variable [IsNoetherian X]

local instance : Fintype (genericPoints X) :=
  (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).fintype

/-- Evaluate an actual Betti zero-class at a complex point. -/
def readZero (x : Scheme.ComplexPoints f) : Betti f 0 →ₗ[ℚ] ℚ :=
  (SingularDegreeZero.evalAt _ x).toLinearMap.comp
    (SingularCochains.cohomologyZeroIso _).hom.hom

def componentGenerator (a : genericPoints X) : Chow f d 0 :=
  fundamentalClass _ _ (pointSupport X a.val) (component_degree f d a)

theorem readZero_generator {a : genericPoints X} (b : genericPoints X)
    {x : Scheme.ComplexPoints f} (hx : x ∈ componentPoints f a) [Decidable (a = b)] :
    readZero f x (componentCycleZero f d (componentGenerator f d b)) = if a = b then 1 else 0 := by
  refine (congrFun (componentCycleZero_normalized f d _ (component_degree f d b)) x).trans ?_
  split
  · next h => subst b; exact Set.indicator_of_mem hx _
  · next h =>
      have hx' : x ∉ componentPoints f b := fun hb ↦ h (component_unique f d hx hb)
      exact Set.indicator_of_notMem hx' _

/-- Read one coefficient on each component and use it on that fundamental cycle. -/
def reconstructZero : Betti f 0 →ₗ[ℚ] Chow f d 0 :=
  ∑ a : genericPoints X, (readZero f (component_nonempty f a).choose).smulRight
    (componentGenerator f d a)

theorem reconstructZero_leftInverse :
    Function.LeftInverse (reconstructZero f d) (componentCycleZero f d) := by
  classical
  suffices (reconstructZero f d).comp (componentCycleZero f d) = LinearMap.id from
    fun z ↦ LinearMap.congr_fun this z
  apply OpenCycleClass.ext
  intro W hW
  obtain ⟨b, rfl⟩ := top_support_component f d W hW
  change reconstructZero f d (componentCycleZero f d (componentGenerator f d b)) =
    componentGenerator f d b
  simp only [reconstructZero, LinearMap.sum_apply, LinearMap.smulRight_apply,
    readZero_generator f d b (component_nonempty f _).choose_spec]
  simp

theorem componentCycleZero_injective : Function.Injective (componentCycleZero f d) :=
  (reconstructZero_leftInverse f d).injective

/-- This is the only remaining topological input to surjectivity in degree zero. -/
def ComponentPaths : Prop :=
  ∀ a : genericPoints X, ∀ x ∈ componentPoints f a, ∀ y ∈ componentPoints f a, Joined x y

theorem reconstructZero_rightInverse (hc : ComponentPaths f) :
    Function.RightInverse (reconstructZero f d) (componentCycleZero f d) := by
  classical
  intro α
  apply (SingularCochains.cohomologyZeroIso _).toLinearEquiv.injective
  apply SingularDegreeZero.eval_injective
  funext x
  change readZero f x (componentCycleZero f d (reconstructZero f d α)) = readZero f x α
  obtain ⟨a, ha⟩ := exists_component_of_point f x
  simp only [reconstructZero, LinearMap.sum_apply, LinearMap.smulRight_apply, map_sum, map_smul,
    readZero_generator f d _ ha]
  simp
  exact SingularDegreeZero.eval_eq_of_joined
    ((SingularCochains.cohomologyZeroIso (Scheme.ComplexPoints f)).hom α)
    (hc a _ (component_nonempty f a).choose_spec _ ha)

theorem componentCycleZero_bijective (hc : ComponentPaths f) :
    Function.Bijective (componentCycleZero f d) :=
  ⟨componentCycleZero_injective f d, (reconstructZero_rightInverse f d hc).surjective⟩

theorem at_zero_of_componentPaths (hc : ComponentPaths f) : At f d 0 (componentCycleZero f d) :=
  fun α _ ↦ ⟨reconstructZero f d α, reconstructZero_rightInverse f d hc α⟩

omit [AlgebraicGeometry.IsNoetherian X] in
/-- In relative dimension zero a component consists of a single complex point. -/
theorem component_subsingleton_zero [SmoothOfRelativeDimension 0 f] (a : genericPoints X)
    (x : Scheme.ComplexPoints f) (hx : x ∈ componentPoints f a)
    (y : Scheme.ComplexPoints f) (hy : y ∈ componentPoints f a) : x = y := by
  let t : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  have hpt (z : Scheme.ComplexPoints f) (hz : z ∈ componentPoints f a) :
      z.hom t = a.val := by
    obtain ⟨u, hu⟩ := hz
    have : Subsingleton (Spec (.of ℂ)) := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
    rw [Subsingleton.elim u t] at hu
    have h : a.val ⤳ z.hom t := by
      rw [pointSupport_support] at hu
      exact specializes_iff_mem_closure.mpr hu
    by_cases h' : z.hom t ⤳ a.val
    · exact (h'.antisymm h).eq
    · have hlt := (DimensionFunction.ofLocallyOfFiniteType ℂ X f).strictMono
        (lt_of_le_not_ge (Scheme.le_iff_specializes.mpr h)
          (fun hle ↦ h' (Scheme.le_iff_specializes.mp hle)))
      have h₁ := DimensionFunction.ofLocallyOfFiniteType_nonneg ℂ X f (z.hom t)
      have h₂ := degree_le_smooth f 0 a.val
      omega
  exact Subtype.ext (ext_of_apply_closedPoint_eq f x.2 y.2
    ((hpt x hx).trans (hpt y hy).symm))

omit [AlgebraicGeometry.IsNoetherian X] in
theorem componentPaths_zero [SmoothOfRelativeDimension 0 f] : ComponentPaths f := by
  intro a x hx y hy
  rw [component_subsingleton_zero f a x hx y hy]

theorem finite_points_zero [SmoothOfRelativeDimension 0 f] : Finite (Scheme.ComplexPoints f) := by
  apply Finite.of_surjective (fun a ↦ (component_nonempty f a).choose)
  intro x
  obtain ⟨a, ha⟩ := exists_component_of_point f x
  exact ⟨a, component_subsingleton_zero f a _ (component_nonempty f a).choose_spec _ ha⟩

theorem discrete_points_zero [SmoothOfRelativeDimension 0 f] :
    DiscreteTopology (Scheme.ComplexPoints f) := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  obtain ⟨a, ha⟩ := exists_component_of_point f x
  have he : {x} = componentPoints f a := Set.ext fun z ↦
    ⟨fun h ↦ (Set.mem_singleton_iff.mp h).symm ▸ ha,
      fun hz ↦ component_subsingleton_zero f a z hz x ha⟩
  rw [he]
  let U : X.Opens := ⟨_, isOpen_top_support f 0 _ (component_degree f 0 a)⟩
  have hU : componentPoints f a = {z : Scheme.ComplexPoints f | z.Mem U} := by
    ext z
    constructor
    · rintro ⟨t, ht⟩
      exact (Scheme.ComplexPoints.mem_iff t).mpr ht
    · intro hz
      obtain ⟨t⟩ : Nonempty (Spec (.of ℂ)) := inferInstance
      exact ⟨t, (Scheme.ComplexPoints.mem_iff t).mp hz⟩
  exact hU.symm ▸ Scheme.ComplexPoints.isOpen_setOf_mem U

theorem at_zero_dim_zero [SmoothOfRelativeDimension 0 f] : At f 0 0 (componentCycleZero f 0) :=
  at_zero_of_componentPaths f 0 (componentPaths_zero f)

end HodgeConjecture.GeometricHodge
