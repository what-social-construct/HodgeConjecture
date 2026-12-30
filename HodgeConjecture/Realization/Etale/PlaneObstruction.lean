module

public import HodgeConjecture.Realization.Etale.QuadricCollision

/-!
# The residual obstruction on a single affine plane

The Kummer obstruction is injective on the plane, since its coordinate
ring is factorial. Only its values on restrictions from the diagonal
kernel have to vanish for the normalized kernel theorem.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleRuling

open AlgebraicGeometry CategoryTheory Opposite EtaleCohomology CategoryTheory.Limits
open EtaleLine

open EtaleTate QuadricEtale

theorem plane_units_first : Subsingleton (H bigUnits 1 plane) := by
  have := affine_polynomial (Polynomial ℂ)
  exact (((cohomology 1).obj bigUnits).mapIso planeIso.op).addCommGroupIsoToAddEquiv.surjective.subsingleton

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The obstruction takes values in the cohomological Brauer group at ℓ. -/
def planeObstruction : E ℓ 2 quadric →+ H bigUnits 2 plane :=
  (kummerObstruction ℓ 1 plane).comp (res ℓ 2 j₀).hom

theorem planeObstruction_killed (x : E ℓ 2 quadric) : ℓ • planeObstruction ℓ x = 0 := by
  have h := (exists_kummerObstruction_iff (π₀ ≫ pA) ℓ 1 (planeObstruction ℓ x)).mp
    ⟨res ℓ 2 j₀ x, rfl⟩
  rwa [pow_one] at h

theorem planeObstruction_zero_iff (x : E ℓ 2 quadric) :
    planeObstruction ℓ x = 0 ↔ res ℓ 2 j₀ x = 0 := by
  change kummerObstruction ℓ 1 plane (res ℓ 2 j₀ x) = 0 ↔ _
  rw [kummerObstruction_zero_iff (π₀ ≫ pA)]
  constructor
  · rintro ⟨y, hy⟩
    rw [plane_units_first.elim y 0, map_zero] at hy
    exact hy.symm
  · exact fun h ↦ ⟨0, (map_zero _).trans h.symm⟩

theorem collision_iff_obstruction (x : E ℓ 2 quadric) :
    Collision ℓ x ↔ planeObstruction ℓ (residual ℓ x) = 0 :=
  (collision_iff_residual_zero ℓ x).trans (planeObstruction_zero_iff ℓ _).symm

theorem primeBound_iff_planeObstruction :
    PrimeQuadricBound ℓ ↔ ∀ x : E ℓ 2 quadric, res ℓ 2 Δ x = 0 → planeObstruction ℓ x = 0 := by
  rw [primeBound_iff_residualCollision]
  exact forall_congr' fun x ↦ forall_congr' fun hx ↦
    (collision_iff_zero ℓ x hx).trans (planeObstruction_zero_iff ℓ x).symm

/-- A sufficient input on the entire affine plane. -/
theorem primeBound_of_plane_torsion_free
    (h : ∀ z : H bigUnits 2 plane, ℓ • z = 0 → z = 0) : PrimeQuadricBound ℓ :=
  (primeBound_iff_planeObstruction ℓ).mpr fun x _ ↦ h _ (planeObstruction_killed ℓ x)

end HodgeConjecture.EtaleRuling
