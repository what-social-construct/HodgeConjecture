module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Detecting a kernel from rationally independent periods

The ambient vector space is finite dimensional over the rationals. The
period target can be infinite dimensional. A lower bound on the number of
independent periods bounds the dimension of the kernel from above.
-/

@[expose] public section

set_option autoImplicit false

namespace HodgeConjecture.PeriodDetection

open Module LinearMap Submodule

variable {V D I J : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup D] [Module ℚ D] [Fintype I] [Fintype J]
  (P : V →ₗ[ℚ] D) {u : I → V} (v : J → V)

/-- The two independent families need only meet a numerical bound.
Neither a generating set of the kernel nor a cycle map is supplied. -/
theorem ker_eq_span (hu : LinearIndependent ℚ u) (hz : ∀ i, P (u i) = 0)
    (hv : LinearIndependent ℚ (P ∘ v))
    (hd : finrank ℚ V ≤ Fintype.card I + Fintype.card J) :
    ker P = span ℚ (Set.range u) := by
  have hi : LinearIndependent ℚ (P.rangeRestrict ∘ v) :=
    LinearIndependent.of_comp (range P).subtype hv
  have hj := hi.fintype_card_le_finrank
  have hr := P.finrank_range_add_finrank_ker
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hz i
  · rw [finrank_span_eq_card hu]
    omega

/-- A functional invariant under operators reversing the given directions
vanishes on the entire kernel. The operators need no group law. -/
theorem detect (hu : LinearIndependent ℚ u) (hz : ∀ i, P (u i) = 0)
    (hv : LinearIndependent ℚ (P ∘ v))
    (hd : finrank ℚ V ≤ Fintype.card I + Fintype.card J)
    (T : I → Module.End ℚ V) (ht : ∀ i, T i (u i) = -u i)
    (φ : Module.Dual ℚ V) (hf : ∀ i, φ.comp (T i) = φ) :
    ker P ≤ ker φ := by
  rw [ker_eq_span P v hu hz hv hd]
  apply span_le.mpr
  rintro _ ⟨i, rfl⟩
  have h := LinearMap.congr_fun (hf i) (u i)
  rw [LinearMap.comp_apply, ht, map_neg] at h
  exact neg_eq_self.mp h

end HodgeConjecture.PeriodDetection
