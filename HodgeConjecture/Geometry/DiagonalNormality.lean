module

public import HodgeConjecture.Geometry.DiagonalSaturation
public import HodgeConjecture.Geometry.MonomialNormality
public import HodgeConjecture.Geometry.ProjNormality

/-!
# Normality of the diagonal toric model

The subset inequalities realize the affine cone's exponent monoid
inside a finite free commutative monoid, with image closed under
nonnegative differences. Integral closedness descends first to its
monoid algebra and then to the projective scheme's local rings.
-/

@[expose] public section

set_option autoImplicit false

namespace HodgeConjecture.DiagonalToric

open ProjectiveToric DiagonalWeights HomogeneousLocalization

universe u

variable (k : Type u) [Field k] (I : Type u) [Fintype I] [DecidableEq I]

/-- Normality of the homogeneous coordinate ring, including the case of
no labels, when the exponent monoid is trivial. -/
theorem ring_isIntegrallyClosed : IsIntegrallyClosed (Ring k I) := by
  apply MonomialNormality.isIntegrallyClosed k (slackMap I) (slackMap_injective I)
  rcases isEmpty_or_nonempty I with hempty | ⟨⟨b⟩⟩
  · intro m n z h
    have hm : m = 0 := by
      apply Subtype.ext
      have hz : semigroup (weight (I := I)) = ⊥ := by
        change AddSubmonoid.closure (Set.range (fun p : I × I ↦ ((1 : ℕ), weight p))) = ⊥
        rw [Set.range_eq_empty, AddSubmonoid.closure_empty]
      exact AddSubmonoid.mem_bot.mp (hz.le m.property)
    rw [hm, map_zero, zero_add] at h
    exact ⟨n,h.symm⟩
  · exact slackMap_saturated b

/-- Every nonzero homogeneous element gives an integrally closed chart ring. -/
theorem away_isIntegrallyClosed {f : Ring k I} {d : ℕ}
    (hf : f ∈ grades k I d) (h0 : f ≠ 0) :
    IsIntegrallyClosed (Away (grades k I) f) := by
  let _ := ring_isIntegrallyClosed k I
  exact ProjNormality.away (grades k I) hf h0

/-- Normality on each of the degree-one coordinate charts. -/
theorem entryChart_isIntegrallyClosed (i j : I) :
    IsIntegrallyClosed (Away (grades k I) (entry k i j)) :=
  away_isIntegrallyClosed k I (entry_mem k i j) (coordinate_ne_zero weight k (i,j))

omit [Fintype I] in
theorem stalk_isDomain (x : variety k I) :
    IsDomain ((variety k I).presheaf.stalk x) :=
  ProjNormality.stalk_isDomain (grades k I) x

/-- Every local ring of the diagonal projective model is integrally closed. -/
theorem stalk_isIntegrallyClosed (x : variety k I) :
    IsIntegrallyClosed ((variety k I).presheaf.stalk x) := by
  let _ := ring_isIntegrallyClosed k I
  exact ProjNormality.stalk (grades k I) x

/-- Scheme normality in terms of the projective local rings. -/
theorem normal (x : variety k I) :
    IsDomain ((variety k I).presheaf.stalk x) ∧
    IsIntegrallyClosed ((variety k I).presheaf.stalk x) :=
  ⟨stalk_isDomain k I x, stalk_isIntegrallyClosed k I x⟩

end HodgeConjecture.DiagonalToric

end
