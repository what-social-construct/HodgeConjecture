module

public import HodgeConjecture.Realization.Etale.PlaneScaling
public import HodgeConjecture.Realization.Etale.PlaneComparison

/-!
# Injectivity on the affine plane from a size bound in one more variable

The singular group is zero, so there is only one possible comparison
homomorphism. The proof of injectivity from countability works entirely
on the source. The size hypothesis concerns ordinary small-site cohomology
on affine three-space in one degree at one level.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleRuling

open AlgebraicGeometry CategoryTheory EtaleCohomology EtaleTate QuadricEtale
open AffinePlaneContraction hiding plane

attribute [local instance] smallGrothendieck

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The unique possible homomorphism in this degree. This definition does
not construct a natural transformation of sites. -/
def planeComparison : smallH ℓ 2 plane 1 →+ SingularAb.planeH2 ℓ := 0

variable (f : smallH ℓ 2 plane 1 →+ SingularAb.planeH2 ℓ)

omit [Fact ℓ.Prime] in
theorem planeComparison_unique : f = planeComparison ℓ :=
  AddMonoidHom.ext fun _ ↦ (SingularAb.planeH2_subsingleton ℓ).elim _ _

/-- One repeated pullback per class suffices. The pair can vary with the class. -/
theorem planeComparison_injective_iff_collision :
    Function.Injective f ↔ ∀ x : smallH ℓ 2 plane 1, ∃ s t : ℂ, s ≠ t ∧
      scalePull ℓ 2 1 s x = scalePull ℓ 2 1 t x := by
  constructor
  · intro hi x
    have hx : x = 0 := hi ((SingularAb.planeH2_subsingleton ℓ).elim _ _)
    exact ⟨0, 1, zero_ne_one, by rw [hx, map_zero, map_zero]⟩
  · intro h
    have hz (x : smallH ℓ 2 plane 1) : x = 0 := by
      obtain ⟨s, t, hst, he⟩ := h x
      exact ((scalePull_eq_iff ℓ 1 1 hst x x).mp he).1
    exact fun x y _ ↦ (hz x).trans (hz y).symm

/-- On this factorial plane the Kummer obstruction also gives the converse. -/
theorem planeComparison_injective_iff_torsion_free :
    Function.Injective f ↔ ∀ z : H bigUnits 2 plane, ℓ • z = 0 → z = 0 := by
  refine ⟨plane_torsion_zero_of_comparison ℓ f, fun h ↦ ?_⟩
  have hs := (kummer_surjective_iff (π₀ ≫ pA) ℓ 1).mpr (by simpa only [pow_one] using h)
  have hz (x : smallH ℓ 2 plane 1) : x = 0 := by
    obtain ⟨y, rfl⟩ := (stageEquiv ℓ 2 plane 1).surjective x
    obtain ⟨a, rfl⟩ := hs y
    rw [plane_units_first.elim a 0, map_zero, map_zero]
  exact fun x y _ ↦ (hz x).trans (hz y).symm

theorem planeComparison_injective_of_countable (h : Countable (smallH ℓ 2 space 1)) :
    Function.Injective f :=
  fun _ _ _ ↦ (plane_subsingleton_of_countable ℓ 1 1 h).elim _ _

theorem planeComparison_injective_of_finite (h : Finite (smallH ℓ 2 space 1)) :
    Function.Injective (planeComparison ℓ) :=
  planeComparison_injective_of_countable ℓ _ inferInstance

theorem rationalCorner_of_space_countable (h : Countable (smallH ℓ 2 space 1)) :
    RationalCorner ℓ :=
  rationalCorner_of_plane_comparison ℓ (planeComparison ℓ)
    (planeComparison_injective_of_countable ℓ _ h)

theorem twisted_line_of_space_countable (h : Countable (smallH ℓ 2 space 1))
    (x : twistedDiagonal ℓ) : ∃! c : ℚ_[ℓ], c • twistedGenerator ℓ = x :=
  twisted_line_of_plane_comparison ℓ (planeComparison ℓ)
    (planeComparison_injective_of_countable ℓ _ h) x

/-- The surface estimate is a consequence of the affine input. -/
theorem primeBound_of_space_countable (h : Countable (smallH ℓ 2 space 1)) :
    PrimeQuadricBound ℓ :=
  primeBound_of_plane_torsion_free ℓ (plane_torsion_zero_of_comparison ℓ (planeComparison ℓ)
    (planeComparison_injective_of_countable ℓ _ h))

theorem kummerPair_bijective_of_space_countable (h : Countable (smallH ℓ 2 space 1)) (n : ℕ) :
    Function.Bijective (kummerPair ℓ n) :=
  kummerPair_bijective ℓ (quadricBound_of_small ℓ
    ((smallQuadricBound_iff_prime ℓ).mpr (primeBound_of_space_countable ℓ h))) n

end HodgeConjecture.EtaleRuling
