module

public import HodgeConjecture.Realization.ClopenReflection
public import HodgeConjecture.Realization.InvolutionCycleClass
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Operators on representatives, Chow classes and realizations

Compatible triples are closed under rational linear combinations and
composition. A clopen reflection and the action of a scheme involution
give concrete elements. Each uses the original quotient map.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.CycleOperators

section Linear

variable {Z C H : Type*} [AddCommGroup Z] [Module ℚ Z] [AddCommGroup C] [Module ℚ C]
  [AddCommGroup H] [Module ℚ H]

/-- The algebra of simultaneous endomorphisms commuting with both maps. -/
def actions (q : Z →ₗ[ℚ] C) (cl : C →ₗ[ℚ] H) :
    Subalgebra ℚ (Module.End ℚ Z × Module.End ℚ C × Module.End ℚ H) where
  carrier := {p | (∀ z, q (p.1 z) = p.2.1 (q z)) ∧ (∀ a, cl (p.2.1 a) = p.2.2 (cl a))}
  zero_mem' := ⟨fun _ ↦ map_zero q, fun _ ↦ map_zero cl⟩
  one_mem' := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  add_mem' {p r} hp hr := by
    constructor
    · intro z
      change q (p.1 z + r.1 z) = p.2.1 (q z) + r.2.1 (q z)
      rw [map_add, hp.1, hr.1]
    · intro a
      change cl (p.2.1 a + r.2.1 a) = p.2.2 (cl a) + r.2.2 (cl a)
      rw [map_add, hp.2, hr.2]
  mul_mem' {p r} hp hr := by
    constructor
    · intro z
      change q (p.1 (r.1 z)) = p.2.1 (r.2.1 (q z))
      rw [hp.1, hr.1]
    · intro a
      change cl (p.2.1 (r.2.1 a)) = p.2.2 (r.2.2 (cl a))
      rw [hp.2, hr.2]
  algebraMap_mem' r := ⟨fun z ↦ map_smul q r z, fun a ↦ map_smul cl r a⟩

variable {q : Z →ₗ[ℚ] C} {cl : C →ₗ[ℚ] H} (p : actions q cl)

theorem class_apply (z : Z) : q (p.val.1 z) = p.val.2.1 (q z) :=
  p.property.1 z

theorem realize_apply (a : C) : cl (p.val.2.1 a) = p.val.2.2 (cl a) :=
  p.property.2 a

theorem realize_raw (z : Z) : cl (q (p.val.1 z)) = p.val.2.2 (cl (q z)) := by
  rw [class_apply, realize_apply]

theorem mem_ker_class {z : Z} (hz : z ∈ LinearMap.ker q) :
    p.val.1 z ∈ LinearMap.ker q := by
  rw [LinearMap.mem_ker, class_apply, LinearMap.mem_ker.mp hz, map_zero]

theorem mem_range {y : H} (hy : y ∈ LinearMap.range cl) :
    p.val.2.2 y ∈ LinearMap.range cl := by
  obtain ⟨a,rfl⟩ := hy
  exact ⟨_, realize_apply p a⟩

theorem sq_eq_one (hz : Function.Involutive p.val.1)
    (hc : Function.Involutive p.val.2.1) (hh : Function.Involutive p.val.2.2) :
    p ^ 2 = 1 := by
  rw [pow_two]
  apply Subtype.ext
  exact Prod.ext (LinearMap.ext hz) (Prod.ext (LinearMap.ext hc) (LinearMap.ext hh))

end Linear

open AlgebraicGeometry CategoryTheory SchemeCycles OpenCycleClass

variable {X : Scheme.{0}} [IsNoetherian X] (f : X ⟶ Spec (.of ℂ))

section Clopen

variable {U V : Scheme.{0}} (δ : DimensionFunction X)
  (i : U ⟶ X) (j : V ⟶ X) [IsOpenImmersion i] [IsOpenImmersion j]
  (h : Set.range i.base = (Set.range j.base)ᶜ) (n : ℤ) (m : ℕ)
  (cl : RationalChowGroup δ n →ₗ[ℚ] SchemeBetti.Cohomology f m)
  (hcl : RespectsSupports f δ n m cl)

/-- Negate one clopen component of a support-respecting realization. -/
def ofClopen : actions (rationalClassMap δ n) cl :=
  ⟨(ClopenReflection.raw δ i j h n, ClopenReflection.chow δ i j h n,
    ClopenReflection.betti f i j h m),
    ClopenReflection.class_raw δ i j h n, ClopenReflection.realize_chow f δ i j h n m cl hcl⟩

theorem ofClopen_sq : ofClopen f δ i j h n m cl hcl ^ 2 = 1 :=
  sq_eq_one _ (ClopenReflection.raw_involutive δ i j h n)
    (ClopenReflection.chow_involutive δ i j h n) (ClopenReflection.betti_involutive f i j h m)

end Clopen

section Involution

open InvolutionCycleClass

variable (e : X ≅ X) (ho : e.hom ≫ f = f) (δ : DimensionFunction X)
    (hd : ∀ W, supportDegree δ (closedImageSubscheme e.hom W) = supportDegree δ W)
    (n : ℤ) (m : ℕ)

/-- Lift a symmetry using its fundamental classes. Only the square law
requires the additional hypothesis that the symmetry is an involution. -/
def ofInvolution (cl : RationalChowGroup δ n →ₗ[ℚ] SchemeBetti.Cohomology f m)
    (hfund : ∀ W hW, cl (fundamentalClass δ n (closedImageSubscheme e.hom W)
      ((hd W).trans hW)) = betti f e ho m (cl (fundamentalClass δ n W hW))) :
    actions (rationalClassMap δ n) cl :=
  ⟨(cyclePush e δ hd n, chowPush e δ hd n, betti f e ho m),
    class_cyclePush e δ hd n, (commutes_iff f e ho δ hd n m cl).mpr hfund⟩

theorem ofInvolution_sq (cl : RationalChowGroup δ n →ₗ[ℚ] SchemeBetti.Cohomology f m)
    (hfund : ∀ W hW, cl (fundamentalClass δ n (closedImageSubscheme e.hom W)
      ((hd W).trans hW)) = betti f e ho m (cl (fundamentalClass δ n W hW)))
    (he : e.hom ≫ e.hom = 𝟙 X) :
    ofInvolution f e ho δ hd n m cl hfund ^ 2 = 1 :=
  sq_eq_one _ (cyclePush_involutive e δ hd n he)
    (chowPush_involutive e δ hd n he) (betti_involutive f e ho m he)

end Involution

end HodgeConjecture.CycleOperators
