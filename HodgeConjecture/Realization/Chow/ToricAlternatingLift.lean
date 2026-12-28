module

public import HodgeConjecture.Realization.Chow.ToricAlternatingProjector
public import HodgeConjecture.LinearAlgebra.ExchangeReadings

/-!
# Lifting the alternating correspondence by exchange

For a linear realization L the only input classes tested here are
selected differences of ordered edges. Their readings may be matched
by other classes, with algebraic representatives for both orientations.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.SplitResidualProbes

open SplitChowCorrespondence SplitChowTranspose ExchangeReadings

universe u

variable (K : Type u) [Field K] {I : Type u} [Fintype I] [DecidableEq I]
    (U : Submodule ℚ (EndAlgebra K I))
    {H Z W : Type*} [AddCommGroup H] [Module ℚ H] [AddCommGroup Z] [Module ℚ Z]
    [AddCommGroup W] [Module ℚ W]
    (cl : Z →ₗ[ℚ] H) (L : EndAlgebra K I →ₗ[ℚ] H)

local notation "A" => alternatingCorrespondence K U

/-- A single linear lift on the entire image can be checked on the
selected cubics, even when U is unstable. -/
theorem lift_alternating_iff (s : H →ₗ[ℚ] Z) :
    (∀ x, cl (s (L (action K A x))) = L (action K A x)) ↔
      ∀ i j : I, i ≠ j → cubic K i j ∈ U → cl (s (L (cubic K i j))) = L (cubic K i j) := by
  have h := comp_alternatingProjection_eq_zero_iff K U ((cl.comp s).comp L - L)
  rw [LinearMap.ext_iff] at h
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.zero_apply, sub_eq_zero] at h
  simp only [action_alternatingCorrespondence]
  exact h

variable (T : Module.End ℚ H) (D : Submodule ℚ H)

theorem negative_of_reversal (hT : ∀ x ∈ U, L (reverseMap K x) = T (L x))
    {i j : I} (hij : i ≠ j) (hc : cubic K i j ∈ U) :
    T (L (cubic K i j)) = -L (cubic K i j) := by
  rw [← hT _ hc, reverse_cubic K hij, map_neg]

variable (domain : ∀ i j : I, i ≠ j → cubic K i j ∈ U → L (cubic K i j) ∈ D)
    (negative : ∀ i j : I, i ≠ j → cubic K i j ∈ U → T (L (cubic K i j)) = -L (cubic K i j))

include domain negative

/-- Exchange-compatible samples determine a single linear lift if and
only if their readings cover the selected cubic readings. -/
theorem exists_lift_alternating_iff (w : H →ₗ[ℚ] W)
    (detect : ∀ x ∈ D, w x = 0 → T x = x) :
    (∃ s : W →ₗ[ℚ] Z, ∀ x, cl (s (w (L (action K A x)))) = L (action K A x)) ↔
      ∀ i j : I, i ≠ j → cubic K i j ∈ U → w (L (cubic K i j)) ∈ readings cl T D w := by
  constructor
  · rintro ⟨s, hs⟩ i j hij hc
    have he := (lift_alternating_iff K U cl L (s.comp w)).mp hs i j hij hc
    exact (negative_iff cl T D w detect (domain i j hij hc) (negative i j hij hc)).mp ⟨_, he⟩
  · intro h
    obtain ⟨s, hs⟩ := exists_lift cl T D w detect
    refine ⟨s, (lift_alternating_iff K U cl L (s.comp w)).mpr ?_⟩
    intro i j hij hc
    exact (hs _ (domain i j hij hc) (h i j hij hc)).trans
      (sign_of_negative T (negative i j hij hc))

/-- With a scalar test the lift has a formula using just two source
classes. Neither ordered edge needs to be in the algebraic image. -/
theorem onePair_alternating (ℓ : H →ₗ[ℚ] ℚ) (detect : ∀ x ∈ D, ℓ x = 0 → T x = x)
    {a b : Z} (ha : cl a ∈ D) (hb : cl b = T (cl a)) (hne : ℓ (cl a) ≠ 0) (x : EndAlgebra K I) :
    cl (onePair cl ℓ a b (L (action K A x))) = L (action K A x) := by
  apply (lift_alternating_iff K U cl L (onePair cl ℓ a b)).mpr _ x
  intro i j hij hc
  exact (realize_onePair cl T D ℓ detect ha hb hne (domain i j hij hc)).trans
    (sign_of_negative T (negative i j hij hc))

end HodgeConjecture.SplitResidualProbes
