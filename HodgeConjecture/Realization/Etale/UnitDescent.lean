module

public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Descent of unit cocycles over a PID

For a faithfully flat algebra over a principal ideal domain, a unit on
the double tensor product satisfying the Čech cocycle identity is the
coboundary of a unit. No finiteness hypothesis on the algebra is needed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.EtaleTate.UnitDescent

open scoped TensorProduct
open Algebra.TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Pull back along the first two coordinates. -/
def face12 : S ⊗[R] S →ₐ[R] S ⊗[R] (S ⊗[R] S) :=
  Algebra.TensorProduct.map (AlgHom.id R S) includeLeft

/-- Pull back along the first and last coordinates. -/
def face13 : S ⊗[R] S →ₐ[R] S ⊗[R] (S ⊗[R] S) :=
  Algebra.TensorProduct.map (AlgHom.id R S) includeRight

/-- Pull back along the last two coordinates. -/
def face23 : S ⊗[R] S →ₐ[R] S ⊗[R] (S ⊗[R] S) :=
  includeRight

@[simp] theorem face12_tmul (x y : S) :
    face12 (x ⊗ₜ[R] y) = x ⊗ₜ[R] (y ⊗ₜ[R] (1 : S)) := rfl

@[simp] theorem face13_tmul (x y : S) :
    face13 (x ⊗ₜ[R] y) = x ⊗ₜ[R] ((1 : S) ⊗ₜ[R] y) := rfl

@[simp] theorem face23_apply (z : S ⊗[R] S) :
    face23 z = (1 : S) ⊗ₜ[R] z := rfl

/-- The multiplicative Čech cocycle condition. -/
def IsCocycle (c : (S ⊗[R] S)ˣ) : Prop :=
  face13 c.val = face12 c.val * face23 c.val

theorem IsCocycle.inv {c : (S ⊗[R] S)ˣ} (hc : IsCocycle c) : IsCocycle c⁻¹ := by
  apply (c.isUnit.map face13).mul_left_cancel
  rw [← map_mul, Units.mul_inv, map_one, hc, mul_mul_mul_comm, ← map_mul, ← map_mul,
    Units.mul_inv, map_one, map_one, one_mul]

/-- The kernel consists of elements x satisfying 1 ⊗ x = (x ⊗ 1)c. -/
def difference (c : (S ⊗[R] S)ˣ) : S →ₗ[R] S ⊗[R] S :=
  includeRight.toLinearMap - LinearMap.mulRight R c.val ∘ₗ includeLeft.toLinearMap

theorem mem_ker_difference {c : (S ⊗[R] S)ˣ} {x : S} :
    x ∈ LinearMap.ker (difference c) ↔
      (1 : S) ⊗ₜ[R] x = (x ⊗ₜ[R] (1 : S)) * c.val := by
  rw [LinearMap.mem_ker]
  change ((1 : S) ⊗ₜ[R] x - (x ⊗ₜ[R] (1 : S)) * c.val = 0) ↔ _
  exact sub_eq_zero

private theorem lTensor_difference (c : (S ⊗[R] S)ˣ) (z : S ⊗[R] S) :
    (difference c).lTensor S z = face13 z - face12 z * face23 c.val := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [LinearMap.lTensor_tmul, face12_tmul, face13_tmul, face23_apply, tmul_mul_tmul, mul_one]
    exact TensorProduct.tmul_sub _ _ _
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add, add_mul, sub_add_sub_comm]

/-- The solutions of the descent equation generate the unit ideal in S.
Indeed, after extending scalars the cocycle itself lies in the kernel. -/
theorem IsCocycle.span_ker_eq_top [Module.Flat R S]
    {c : (S ⊗[R] S)ˣ} (hc : IsCocycle c) :
    Ideal.span (LinearMap.ker (difference c) : Set S) = ⊤ := by
  have h : (difference c).lTensor S c.val = 0 :=
    (lTensor_difference c c.val).trans (sub_eq_zero.mpr hc)
  obtain ⟨z, hz⟩ := (Module.Flat.lTensor_exact S
    (LinearMap.exact_subtype_ker_map (difference c)) c.val).mp h
  apply Ideal.eq_top_of_isUnit_mem _ _ (c.isUnit.map (lmul' R))
  rw [← hz]
  clear hz
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [LinearMap.lTensor_tmul]
    exact Ideal.mul_mem_left _ x (Ideal.subset_span y.property)
  | add x y hx hy =>
    rw [map_add, map_add]
    exact add_mem hx hy

private theorem exists_mul_ne_zero {M : Submodule R S} (hM : Ideal.span (M : Set S) = ⊤)
    {y : S} (hy : y ≠ 0) : ∃ x ∈ M, x * y ≠ 0 := by
  by_contra! h
  have hle : Ideal.span (M : Set S) ≤ LinearMap.ker (LinearMap.mulRight S y) :=
    Ideal.span_le.mpr fun x hx ↦ h x hx
  rw [hM] at hle
  have hzero : 1 * y = 0 := hle (Submodule.mem_top : (1 : S) ∈ (⊤ : Ideal S))
  exact hy (one_mul y ▸ hzero)

variable [Module.FaithfullyFlat R S]

/-- A solution of the descent equation times a solution for the inverse
cocycle lies in the image of the base ring. -/
theorem mul_mem_range {c : (S ⊗[R] S)ˣ} {x y : S}
    (hx : x ∈ LinearMap.ker (difference c)) (hy : y ∈ LinearMap.ker (difference c⁻¹)) :
    x * y ∈ Set.range (algebraMap R S) := by
  refine (Algebra.IsEffective.of_faithfullyFlat R S (x * y)).mp ?_
  rw [includeLeftSubRight_apply, sub_eq_zero]
  have e := congrArg₂ (· * ·) (mem_ker_difference.mp hx) (mem_ker_difference.mp hy)
  rw [mul_mul_mul_comm _ c.val, Units.mul_inv, mul_one, tmul_mul_tmul, tmul_mul_tmul,
    one_mul] at e
  exact e.symm

open Submodule.IsPrincipal

/-- If multiplication by y carries M into the base and does not vanish
identically, M is isomorphic to an ideal of the base. Over a PID this
supplies a single generator, which is a unit if M generates S. -/
private theorem exists_unit_mem [IsDomain R] [IsPrincipalIdealRing R]
    {M : Submodule R S} (hM : Ideal.span (M : Set S) = ⊤) {x y : S}
    (hxy : x * y ≠ 0) (hx : x ∈ M)
    (hy : ∀ z ∈ M, z * y ∈ Set.range (algebraMap R S)) :
    ∃ u : Sˣ, (u : S) ∈ M := by
  obtain ⟨r, hr⟩ := hy x hx
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, map_zero] at hr
    exact hxy hr.symm
  let I : Ideal R :=
    (M.map (LinearMap.mulRight R y)).comap (Algebra.linearMap R S)
  obtain ⟨u, hu, eu⟩ := Submodule.mem_map.mp (show
    Algebra.linearMap R S (generator I) ∈ M.map (LinearMap.mulRight R y) from generator_mem I)
  have hdiv : ∀ z ∈ M, u ∣ z := by
    intro z hz
    obtain ⟨a, ha⟩ := hy z hz
    have haI : a ∈ I := Submodule.mem_map.mpr ⟨z, hz, ha.symm⟩
    obtain ⟨b, hb⟩ := (mem_iff_eq_smul_generator I).mp haI
    refine ⟨algebraMap R S b, smul_right_injective S hr0 ?_⟩
    change u * y = algebraMap R S (generator I) at eu
    dsimp only
    rw [Algebra.smul_def, Algebra.smul_def, hr]
    calc
      x * y * z = x * (z * y) := by rw [mul_assoc, mul_comm y]
      _ = x * y * (u * algebraMap R S b) := by
        rw [← ha, hb, smul_eq_mul, map_mul, ← eu]
        ac_rfl
  have hu' : IsUnit u := by
    rw [← Ideal.span_singleton_eq_top, eq_top_iff, ← hM, Ideal.span_le]
    exact fun z hz ↦ Ideal.mem_span_singleton.mpr (hdiv z hz)
  exact ⟨hu'.unit, hu⟩

/-- Every multiplicative cocycle along a faithfully flat algebra over a
PID is a coboundary. -/
theorem IsCocycle.exists_unit [IsDomain R] [IsPrincipalIdealRing R]
    {c : (S ⊗[R] S)ˣ} (hc : IsCocycle c) :
    ∃ s : Sˣ, c.val * ((s : S) ⊗ₜ[R] (1 : S)) = (1 : S) ⊗ₜ[R] (s : S) := by
  have : Nontrivial S := (FaithfulSMul.algebraMap_injective R S).nontrivial
  obtain ⟨y, hy, hy'⟩ := exists_mul_ne_zero hc.inv.span_ker_eq_top (one_ne_zero (α := S))
  rw [mul_one] at hy'
  obtain ⟨x, hx, hxy⟩ := exists_mul_ne_zero hc.span_ker_eq_top hy'
  obtain ⟨s, hs⟩ := exists_unit_mem hc.span_ker_eq_top hxy hx
    (fun _ hz ↦ mul_mem_range hz hy)
  exact ⟨s, (mul_comm _ _).trans (mem_ker_difference.mp hs).symm⟩

universe u

/-- The same descent criterion stated on points of arbitrary R-algebras. -/
theorem exists_unit_of_cocycle {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] [IsDomain R] [IsPrincipalIdealRing R]
    (c : (S ⊗[R] S)ˣ)
    (h : ∀ (T : Type u) [CommRing T] [Algebra R T] (u v w : S →ₐ[R] T),
      lift u v (fun _ _ ↦ Commute.all _ _) c.val *
        lift v w (fun _ _ ↦ Commute.all _ _) c.val =
        lift u w (fun _ _ ↦ Commute.all _ _) c.val) :
    ∃ s : Sˣ, c.val * ((s : S) ⊗ₜ[R] (1 : S)) = (1 : S) ⊗ₜ[R] (s : S) := by
  let u : S →ₐ[R] S ⊗[R] (S ⊗[R] S) := includeLeft
  let v : S →ₐ[R] S ⊗[R] (S ⊗[R] S) := includeRight.comp includeLeft
  let w : S →ₐ[R] S ⊗[R] (S ⊗[R] S) := includeRight.comp includeRight
  have h12 : lift u v (fun _ _ ↦ Commute.all _ _) = face12 := by
    apply Algebra.TensorProduct.ext <;> simp <;> rfl
  have h13 : lift u w (fun _ _ ↦ Commute.all _ _) = face13 := by
    apply Algebra.TensorProduct.ext <;> simp <;> rfl
  have h23 : lift v w (fun _ _ ↦ Commute.all _ _) = face23 := by
    apply Algebra.TensorProduct.ext <;> simp <;> rfl
  apply IsCocycle.exists_unit
  have hh := h _ u v w
  rw [h12, h13, h23] at hh
  exact hh.symm

end HodgeConjecture.EtaleTate.UnitDescent
