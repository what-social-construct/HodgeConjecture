module

public import HodgeConjecture.Realization.Etale.QuadraticSign

/-!
# The full diagonal kernel as a twisted fixed space

Keep the symmetric part of a class and multiply its antisymmetric part
by the quadratic generator. Coefficient conjugation then cancels the
exchange sign. Reading the two coefficients and adding recovers the
original class without any generation assumption on the cohomology.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleRuling

open GaloisDescent PadicQuadratic QuadricEtale
open scoped TensorProduct

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "K" => ℚ_[ℓ]
local notation "N" => Coefficients ℓ

section
variable {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V]

private def pack : V × V →ₗ[K] N ⊗[K] V :=
  (TensorProduct.mk K N V 1).coprod (TensorProduct.mk K N V (omega ℓ))

private theorem pack_apply (u v : V) :
    pack ℓ (u, v) = (1 : N) ⊗ₜ[K] u + omega ℓ ⊗ₜ[K] v := rfl

private theorem pack_injective : Function.Injective (pack (V := V) ℓ) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨u,v⟩ h
  rw [pack_apply] at h
  have h' := congrArg (scalarAction (conjugation ℓ)) h
  rw [map_add, scalarAction_tmul, map_one, scalarAction_tmul, conjugation_omega,
    TensorProduct.neg_tmul, ← sub_eq_add_neg, map_zero, sub_eq_zero] at h'
  rw [← h', ← two_smul K, smul_eq_zero, or_iff_right two_ne_zero] at h
  exact Prod.ext ((tmul_eq_zero_iff_of_ne_zero one_ne_zero _).mp h)
    ((tmul_eq_zero_iff_of_ne_zero (omega_ne_zero ℓ) _).mp (h'.symm.trans h))

end

/-- Classes in the extended diagonal kernel fixed by exchange followed by
quadratic conjugation. This is a vector space over the original field. -/
def twistedDiagonal : Submodule K (N ⊗[K] Surface ℓ) :=
  LinearMap.ker (((QuadricEtale.restrict ℓ).baseChange N).restrictScalars K) ⊓
    LinearMap.ker ((scalarAction (conjugation ℓ)).comp
      (((QuadricEtale.swap ℓ).baseChange N).restrictScalars K) - LinearMap.id)

theorem mem_twistedDiagonal (x : N ⊗[K] Surface ℓ) :
    x ∈ twistedDiagonal ℓ ↔ (QuadricEtale.restrict ℓ).baseChange N x = 0 ∧
      scalarAction (conjugation ℓ) ((QuadricEtale.swap ℓ).baseChange N x) = x := by
  rw [twistedDiagonal, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker,
    LinearMap.sub_apply, sub_eq_zero]
  rfl

private theorem pack_mem (u v : Surface ℓ) :
    pack ℓ (u, v) ∈ twistedDiagonal ℓ ↔
      (QuadricEtale.restrict ℓ u = 0 ∧ QuadricEtale.restrict ℓ v = 0) ∧
      (QuadricEtale.swap ℓ u = u ∧ QuadricEtale.swap ℓ v = -v) := by
  rw [mem_twistedDiagonal, pack_apply, map_add, LinearMap.baseChange_tmul,
    LinearMap.baseChange_tmul, map_add, LinearMap.baseChange_tmul,
    LinearMap.baseChange_tmul, map_add, scalarAction_tmul, map_one, scalarAction_tmul,
    conjugation_omega, TensorProduct.neg_tmul, ← TensorProduct.tmul_neg]
  change (pack ℓ (QuadricEtale.restrict ℓ u, QuadricEtale.restrict ℓ v) = 0 ∧
    pack ℓ (QuadricEtale.swap ℓ u, -QuadricEtale.swap ℓ v) = pack ℓ (u, v)) ↔ _
  rw [map_eq_zero_iff _ (pack_injective ℓ), (pack_injective ℓ).eq_iff, Prod.ext_iff,
    Prod.ext_iff]
  exact and_congr Iff.rfl (and_congr Iff.rfl neg_eq_iff_eq_neg)

private def splitExchange : Surface ℓ →ₗ[K] Surface ℓ × Surface ℓ :=
  ((2 : K)⁻¹ • (LinearMap.id + QuadricEtale.swap ℓ)).prod
    ((2 : K)⁻¹ • (LinearMap.id - QuadricEtale.swap ℓ))

private theorem splitExchange_apply (z : Surface ℓ) :
    splitExchange ℓ z =
      ((2 : K)⁻¹ • (z + QuadricEtale.swap ℓ z), (2 : K)⁻¹ • (z - QuadricEtale.swap ℓ z)) :=
  rfl

private theorem splitExchange_sum (z : Surface ℓ) :
    (splitExchange ℓ z).1 + (splitExchange ℓ z).2 = z := by
  rw [splitExchange_apply]
  change (2 : K)⁻¹ • (z + QuadricEtale.swap ℓ z) + (2 : K)⁻¹ • (z - QuadricEtale.swap ℓ z) = z
  rw [← smul_add, sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero,
    ← two_smul K, inv_smul_smul₀ two_ne_zero]

private theorem splitExchange_of_signs (u v : Surface ℓ) (hu : QuadricEtale.swap ℓ u = u)
    (hv : QuadricEtale.swap ℓ v = -v) : splitExchange ℓ (u + v) = (u, v) := by
  rw [splitExchange_apply, map_add, hu, hv, sub_eq_add_neg, neg_add, neg_neg,
    add_add_add_comm u v u (-v), add_neg_cancel, add_zero,
    add_add_add_comm u v (-u) v, add_neg_cancel, zero_add, ← two_smul K,
    ← two_smul K, inv_smul_smul₀ two_ne_zero, inv_smul_smul₀ two_ne_zero]

private def diagonalLift :
    LinearMap.ker (QuadricEtale.restrict ℓ) →ₗ[K] twistedDiagonal ℓ :=
  (((pack ℓ).comp (splitExchange ℓ)).comp
    (LinearMap.ker (QuadricEtale.restrict ℓ)).subtype).codRestrict (twistedDiagonal ℓ) fun z ↦ by
      change pack ℓ (splitExchange ℓ z.val) ∈ twistedDiagonal ℓ
      have hz := LinearMap.mem_ker.mp z.property
      rw [splitExchange_apply, pack_mem]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · rw [map_smul, map_add, restrict_swap, hz, add_zero, smul_zero]
      · rw [map_smul, map_sub, restrict_swap, sub_self, smul_zero]
      · rw [map_smul, map_add, QuadricEtale.involutive ℓ, add_comm]
      · rw [map_smul, map_sub, QuadricEtale.involutive ℓ, ← neg_sub, smul_neg]

private theorem diagonalLift_bijective : Function.Bijective (diagonalLift ℓ) := by
  constructor
  · intro z y h
    have he : splitExchange ℓ z.val = splitExchange ℓ y.val :=
      pack_injective ℓ (congrArg Subtype.val h)
    apply Subtype.ext
    rw [← splitExchange_sum ℓ z.val, he, splitExchange_sum]
  · rintro ⟨x, hx⟩
    obtain ⟨u, v, rfl⟩ := tensor_expansion ℓ x
    obtain ⟨⟨hu, hv⟩, su, sv⟩ := (pack_mem ℓ u v).mp hx
    refine ⟨⟨u + v, LinearMap.mem_ker.mpr (by rw [map_add, hu, hv, add_zero])⟩, ?_⟩
    apply Subtype.ext
    change pack ℓ (splitExchange ℓ (u + v)) = pack ℓ (u, v)
    rw [splitExchange_of_signs ℓ _ _ su sv]

/-- The exchange eigenspaces give an explicit descent coordinate on the
full twisted fixed locus of the diagonal kernel. -/
@[no_expose] def twistedDiagonalEquiv :
    LinearMap.ker (QuadricEtale.restrict ℓ) ≃ₗ[K] twistedDiagonal ℓ :=
  LinearEquiv.ofBijective (diagonalLift ℓ) (diagonalLift_bijective ℓ)

theorem twistedDiagonalEquiv_apply (z : LinearMap.ker (QuadricEtale.restrict ℓ)) :
    (twistedDiagonalEquiv ℓ z).val =
      (1 : N) ⊗ₜ[K] ((2 : K)⁻¹ • (z.val + QuadricEtale.swap ℓ z.val)) +
      omega ℓ ⊗ₜ[K] ((2 : K)⁻¹ • (z.val - QuadricEtale.swap ℓ z.val)) := by
  change pack ℓ (splitExchange ℓ z.val) = _
  rw [splitExchange_apply, pack_apply]

/-- The inverse sums the two original coefficients. -/
theorem twistedDiagonalEquiv_symm_apply (x : twistedDiagonal ℓ) (u v : Surface ℓ)
    (hx : x.val = (1 : N) ⊗ₜ[K] u + omega ℓ ⊗ₜ[K] v) :
    ((twistedDiagonalEquiv ℓ).symm x).val = u + v := by
  have h := congrArg Subtype.val ((twistedDiagonalEquiv ℓ).apply_symm_apply x)
  rw [twistedDiagonalEquiv_apply, hx] at h
  have he : splitExchange ℓ ((twistedDiagonalEquiv ℓ).symm x).val = (u, v) :=
    pack_injective ℓ h
  rw [← splitExchange_sum ℓ ((twistedDiagonalEquiv ℓ).symm x).val, he]

theorem twistedDiagonalEquiv_normalized :
    (twistedDiagonalEquiv ℓ ⟨normalizedCycle ℓ, (normalizedCycle_properties ℓ).1⟩).val =
      omega ℓ ⊗ₜ[K] normalizedCycle ℓ := by
  rw [twistedDiagonalEquiv_apply]
  simp only [(normalizedCycle_properties ℓ).2.1, add_neg_cancel, smul_zero,
    TensorProduct.tmul_zero, zero_add, sub_neg_eq_add, ← two_smul K,
    inv_smul_smul₀ (two_ne_zero : (2 : K) ≠ 0)]

theorem twistedDiagonalEquiv_multiple (c : K) :
    (twistedDiagonalEquiv ℓ (c • ⟨normalizedCycle ℓ, (normalizedCycle_properties ℓ).1⟩)).val =
      omega ℓ ⊗ₜ[K] (c • normalizedCycle ℓ) := by
  rw [map_smul, Submodule.coe_smul_of_tower, twistedDiagonalEquiv_normalized,
    TensorProduct.tmul_smul]

end HodgeConjecture.EtaleRuling
