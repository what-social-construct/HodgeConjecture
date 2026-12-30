module

public import HodgeConjecture.Realization.Etale.QuadricPrime
public import HodgeConjecture.Realization.Etale.QuadricScalarExtension

/-!
# The ruling comparison normalized by the Kummer class

The étale input is the image of the Laurent transition. The resulting
map on Betti ruling coordinates is injective. The finite bound on the
quadric suffices for surjectivity.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricBettiEtale

open EtaleLine QuadricEtale
open scoped TensorProduct

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- An injective comparison with no generator or cardinality hypotheses. -/
theorem normalized_injective :
    Function.Injective (extended ℓ (rationalHyperplane ℓ)) :=
  extended_injective ℓ _ (rationalHyperplane_ne_zero ℓ)

theorem normalized_delta :
    extended ℓ (rationalHyperplane ℓ) (1 ⊗ₜ[ℚ] QuadricReflection.delta) =
      normalizedCycle ℓ :=
  extended_delta ℓ _

theorem normalized_preimage_kernel :
    ((LinearMap.ker (QuadricEtale.restrict ℓ)).restrictScalars ℚ).comap
      (comparison ℓ (rationalHyperplane ℓ)) = LinearMap.ker QuadricSpecialization.specialize :=
  preimage_kernel ℓ _ (rationalHyperplane_ne_zero ℓ)

/-- The ruling map with the same fixed normalization is bijective under the
single small-site estimate modulo ℓ. -/
theorem normalized_bijective (h : PrimeQuadricBound ℓ) :
    Function.Bijective (extended ℓ (rationalHyperplane ℓ)) := by
  have hq := quadricBound_of_small ℓ ((smallQuadricBound_iff_prime ℓ).mpr h)
  have hl := lineBound_of_quadric ℓ hq
  have e : Function.Bijective (extended ℓ (generator ℓ (coordinates ℓ hl))) :=
    (rulingEquiv ℓ (coordinates ℓ hl) hq).bijective
  rwa [generator, coordinates_symm_one] at e

end HodgeConjecture.QuadricBettiEtale
