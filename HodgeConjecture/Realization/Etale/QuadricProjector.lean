module

public import HodgeConjecture.Realization.Etale.QuadricReconstruction

/-!
# A projector onto the signed ruling classes

Take the difference between the two exchanged sections and divide by two
in rational étale cohomology. The resulting coefficient recovers the input
of the signed ruling map exactly. This gives an equivariant projector
before any dimension or generation theorem for the surface.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricEtale

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Project to signed rulings using both sections symmetrically. -/
def signedProjector : Module.End ℚ_[ℓ] (Surface ℓ) :=
  (aVanishingCycle ℓ).comp ((2 : ℚ_[ℓ])⁻¹ • (probe ℓ - (probe ℓ).comp (swap ℓ)))

theorem signedProjector_apply (z : Surface ℓ) :
    signedProjector ℓ z =
      aVanishingCycle ℓ ((2 : ℚ_[ℓ])⁻¹ • (probe ℓ z - probe ℓ (swap ℓ z))) := rfl

@[simp]
theorem signedProjector_signed (a : Line ℓ) :
    signedProjector ℓ (aVanishingCycle ℓ a) = aVanishingCycle ℓ a := by
  rw [signedProjector_apply, swap_aVanishingCycle, map_neg, probe_signed, sub_neg_eq_add,
    ← two_smul ℚ_[ℓ], inv_smul_smul₀ two_ne_zero]

theorem signedProjector_idempotent : IsIdempotentElem (signedProjector ℓ) := by
  apply LinearMap.ext
  intro z
  change signedProjector ℓ (signedProjector ℓ z) = signedProjector ℓ z
  rw [signedProjector_apply ℓ z, signedProjector_signed]

theorem signedProjector_range :
    LinearMap.range (signedProjector ℓ) = LinearMap.range (aVanishingCycle ℓ) := by
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    exact ⟨_, (signedProjector_apply ℓ z).symm⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨_, signedProjector_signed ℓ a⟩

@[simp]
theorem restrict_signedProjector (z : Surface ℓ) :
    restrict ℓ (signedProjector ℓ z) = 0 := by
  rw [signedProjector_apply, restrict_aVanishingCycle]

theorem signedProjector_swap (z : Surface ℓ) :
    signedProjector ℓ (swap ℓ z) = -signedProjector ℓ z := by
  rw [signedProjector_apply, involutive ℓ z, signedProjector_apply, ← map_neg, ← smul_neg,
    neg_sub]

theorem signedProjector_commute : Commute (signedProjector ℓ) (swap ℓ) := by
  apply LinearMap.ext
  intro z
  change signedProjector ℓ (swap ℓ z) = swap ℓ (signedProjector ℓ z)
  rw [signedProjector_swap, signedProjector_apply ℓ z, swap_aVanishingCycle]

/-- This projector equals the full sign projector exactly when all
exchange differences belong to the signed ruling image. -/
theorem signedProjector_eq_iff :
    signedProjector ℓ = (2 : ℚ_[ℓ])⁻¹ • (1 - swap ℓ) ↔
      LinearMap.range (swap ℓ - 1) = LinearMap.range (aVanishingCycle ℓ) := by
  constructor
  · intro h
    apply le_antisymm _ (signed_le_image ℓ)
    rintro _ ⟨z,rfl⟩
    have he : (swap ℓ - 1) z = (-2 : ℚ_[ℓ]) • signedProjector ℓ z := by
      rw [h, LinearMap.smul_apply, neg_smul, smul_inv_smul₀ two_ne_zero,
        LinearMap.sub_apply, LinearMap.sub_apply, neg_sub]
    rw [he, ← signedProjector_range]
    exact (LinearMap.range (signedProjector ℓ)).smul_mem _ ⟨z,rfl⟩
  · intro h
    apply LinearMap.ext
    intro z
    have hz : z - swap ℓ z ∈ LinearMap.range (aVanishingCycle ℓ) := by
      rw [← h]
      exact ⟨-z, by rw [map_neg, LinearMap.sub_apply, Module.End.one_apply, neg_sub]⟩
    have he : signedProjector ℓ (z - swap ℓ z) = z - swap ℓ z := by
      obtain ⟨a,ha⟩ := hz
      rw [← ha, signedProjector_signed]
    rw [map_sub, signedProjector_swap, sub_neg_eq_add, ← two_smul ℚ_[ℓ]] at he
    change signedProjector ℓ z = (2 : ℚ_[ℓ])⁻¹ • (z - swap ℓ z)
    rw [← he, inv_smul_smul₀ two_ne_zero]

theorem signedProjector_of_bound (h : SizeBound ℓ) :
    signedProjector ℓ = (2 : ℚ_[ℓ])⁻¹ • (1 - swap ℓ) := by
  obtain ⟨hi, hk⟩ := fixed_diagonal_of_bound ℓ h
  exact (signedProjector_eq_iff ℓ).mpr (hi.trans hk)

end HodgeConjecture.QuadricEtale
