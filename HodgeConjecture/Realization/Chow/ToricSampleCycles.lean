module

public import HodgeConjecture.Realization.Chow.ToricAlgebraicStability
import Mathlib.Tactic.NormNum

/-!
# Recovering signed representatives from one sample

Apply the two flip differences and the sum or difference with reversal.
Only the relevant nonzero reading of the starting sample is divided out.
The construction commutes with passage to a quotient.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ToricTransport

open SplitChowCorrespondence SplitResidualProbes SplitChowTranspose

universe u

variable (K : Type u) [Field K] {I : Type u} [Fintype I] [DecidableEq I]
    (U : Submodule ℚ (EndAlgebra K I))
    {Z H W : Type*} [AddCommGroup Z] [Module ℚ Z] [AddCommGroup H] [Module ℚ H]
    [AddCommGroup W] [Module ℚ W]
    (cl : Z →ₗ[ℚ] H) (L : EndAlgebra K I →ₗ[ℚ] H)
    (F : I → Module.End ℚ Z) (T : Module.End ℚ Z)

def differences (i j : I) (z : Z) : Z :=
  let y := z - F j z
  y - F i y

def quadraticLift (x : EndAlgebra K I) (i j : I) (z : Z) : Z :=
  let y := differences F i j z
  (8 * symmetricReading K i j x)⁻¹ • (y + T y)

def cubicLift (x : EndAlgebra K I) (i j : I) (z : Z) : Z :=
  let y := differences F i j z
  (8 * pairReading K i j x)⁻¹ • (y - T y)

variable (hs : Stable K U) (h : Compatible K U cl L F T)
  {x : EndAlgebra K I} (hx : x ∈ U) {z : Z} (hz : cl z = L x)

include hs h hx hz in
theorem realize_differences (i j : I) :
    cl (differences F i j z) = L (flipDifference K i (flipDifference K j x)) := by
  have he : cl (z - F j z) = L (flipDifference K j x) := by
    rw [map_sub, (h x hx z hz).1, hz, ← map_sub]
    rfl
  have hy := flipDifference_mem K hs hx j
  change cl ((z - F j z) - F i (z - F j z)) = _
  rw [map_sub, (h _ hy _ he).1, he, ← map_sub]
  rfl

include hs h hx hz in
theorem realize_quadraticLift {i j : I} (hij : i ≠ j) (hn : symmetricReading K i j x ≠ 0) :
    cl (quadraticLift K F T x i j z) = L (quadratic K i j) := by
  have hy := flipDifference_mem K hs (flipDifference_mem K hs hx j) i
  have he := realize_differences K U cl L F T hs h hx hz i j
  rw [quadraticLift, map_smul, map_add, (h _ hy _ he).2, he, ← map_add,
    extract_quadratic K hij, ← mul_smul, map_smul,
    inv_smul_smul₀ (mul_ne_zero (by norm_num : (8 : ℚ) ≠ 0) hn)]

include hs h hx hz in
theorem realize_cubicLift {i j : I} (hij : i ≠ j) (hn : pairReading K i j x ≠ 0) :
    cl (cubicLift K F T x i j z) = L (cubic K i j) := by
  have hy := flipDifference_mem K hs (flipDifference_mem K hs hx j) i
  have he := realize_differences K U cl L F T hs h hx hz i j
  rw [cubicLift, map_smul, map_sub, (h _ hy _ he).2, he, ← map_sub,
    extract_cubic K hij, ← mul_smul, map_smul,
    inv_smul_smul₀ (mul_ne_zero (by norm_num : (8 : ℚ) ≠ 0) hn)]

variable (q : Z →ₗ[ℚ] W) (G : I → Module.End ℚ W) (S : Module.End ℚ W)
  (hf : ∀ i z, q (F i z) = G i (q z)) (ht : ∀ z, q (T z) = S (q z))

include hf ht

theorem lifts_natural (x : EndAlgebra K I) (i j : I) (z : Z) :
    q (quadraticLift K F T x i j z) = quadraticLift K G S x i j (q z) ∧
    q (cubicLift K F T x i j z) = cubicLift K G S x i j (q z) := by
  simp only [quadraticLift, cubicLift, differences, map_smul, map_add, map_sub, hf, ht, and_self]

/-- Compatibility may be verified before or after quotienting cycles. -/
theorem compatible_quotient_iff (c : W →ₗ[ℚ] H) (hq : Function.Surjective q) :
    Compatible K U (c.comp q) L F T ↔ Compatible K U c L G S := by
  constructor
  · intro hc x hx w hw
    obtain ⟨z,rfl⟩ := hq w
    simpa only [LinearMap.comp_apply, hf, ht] using hc x hx z hw
  · intro hc x hx z hz
    simpa only [LinearMap.comp_apply, hf, ht] using hc x hx (q z) hz

end HodgeConjecture.ToricTransport
