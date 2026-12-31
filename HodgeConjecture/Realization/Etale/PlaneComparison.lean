module

public import HodgeConjecture.Realization.Betti.SingularAb
public import HodgeConjecture.Realization.Etale.SignedTower

/-!
# Excluding the signed tower by comparison on the plane

Only the injective direction of degree-two comparison at level one
on the affine plane is taken as input. No comparison on the projective
surface or compatibility of comparison maps across levels is needed.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleRuling

open AlgebraicGeometry CategoryTheory EtaleCohomology EtaleTate QuadricEtale
open scoped TensorProduct

attribute [local instance] smallGrothendieck

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- A prime obstruction on the plane has a lift with finite coefficients.
An injective comparison into the contractible plane forces it to vanish. -/
theorem plane_torsion_zero_of_comparison
    (compare : smallH ℓ 2 plane 1 →+ SingularAb.planeH2 ℓ)
    (hi : Function.Injective compare)
    (z : H bigUnits 2 plane) (hz : ℓ • z = 0) : z = 0 := by
  obtain ⟨x, rfl⟩ := (exists_kummerObstruction_iff (π₀ ≫ pA) ℓ 1 z).mpr (by rwa [pow_one])
  have he : x = 0 := (stageEquiv ℓ 2 plane 1).injective
    (hi ((SingularAb.planeH2_subsingleton ℓ).elim _ _))
  rw [he, map_zero]

theorem rationalCorner_of_plane_comparison
    (compare : smallH ℓ 2 plane 1 →+ SingularAb.planeH2 ℓ)
    (hi : Function.Injective compare) : RationalCorner ℓ := by
  by_contra h
  obtain ⟨z, i, j, hz, hc, _, _, ho⟩ := (not_rationalCorner_iff_chart_orders ℓ).mp h
  have he : unitsPull₂ (corner i j) (z 1) = 0 := by
    apply plane_torsion_zero_of_comparison ℓ compare hi
    rw [← map_nsmul, show ℓ • z 1 = 0 from (hc 0).trans hz, map_zero]
  have h₁ := ho 1
  rw [he, addOrderOf_zero, pow_one] at h₁
  exact (Fact.out : ℓ.Prime).ne_one h₁.symm

/-- The combined fixed locus is the signed line over the original field,
conditional on the stated comparison input. -/
theorem twisted_line_of_plane_comparison
    (compare : smallH ℓ 2 plane 1 →+ SingularAb.planeH2 ℓ)
    (hi : Function.Injective compare) (x : twistedDiagonal ℓ) :
    ∃! c : ℚ_[ℓ], c • twistedGenerator ℓ = x := by
  obtain ⟨hd, hs⟩ := (mem_twistedDiagonal ℓ x.val).mp x.property
  obtain ⟨c, hc, hu⟩ := (rationalCorner_iff_twisted_line ℓ).mp
    (rationalCorner_of_plane_comparison ℓ compare hi) x.val hd hs
  have he (a : ℚ_[ℓ]) : (a • twistedGenerator ℓ).val =
      PadicQuadratic.omega ℓ ⊗ₜ[ℚ_[ℓ]] (a • normalizedCycle ℓ) := by
    rw [Submodule.coe_smul_of_tower, twistedGenerator_val, TensorProduct.tmul_smul]
  refine ⟨c, Subtype.ext ((he c).trans hc), fun a ha ↦ hu a ?_⟩
  exact (he a).symm.trans (congrArg Subtype.val ha)

end HodgeConjecture.EtaleRuling
