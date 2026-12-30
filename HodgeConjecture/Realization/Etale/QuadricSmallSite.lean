module

public import HodgeConjecture.Realization.Etale.TowerComparison
public import HodgeConjecture.Realization.Etale.QuadricVanishingLine

/-!
# The two finite-level inputs on the small étale sites

Cyclic coordinates for the line and a bound for the quadric suffice
on the usual small sites. No comparison of scheme pullbacks between
the two site models is required for these objectwise inputs.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricEtale

open AlgebraicGeometry EtaleTate

variable (ℓ : ℕ) [Fact ℓ.Prime]

abbrev SmallLineCoordinates :=
  EtaleAdic.Tower.Coordinates (smallTower ℓ 2 (projectiveLine ℂ))

def SmallQuadricBound : Prop :=
  ∀ n, Finite (smallH ℓ 2 (projectiveLineProduct ℂ) n) ∧
    Nat.card (smallH ℓ 2 (projectiveLineProduct ℂ) n) ≤ (ℓ ^ n) ^ 2

/-- The power-map square is essential for transporting the line coordinates. -/
def lineCoordinatesOfSmall (c : SmallLineCoordinates ℓ) : LineCoordinates ℓ where
  coord n := (stageEquiv ℓ 2 (projectiveLine ℂ) n).trans (c.coord n)
  comm n x := by
    simp only [AddEquiv.trans_apply, stageEquiv_step]
    exact c.comm n _

theorem quadricBound_of_small (h : SmallQuadricBound ℓ) : QuadricBound ℓ := by
  intro n
  let e := (stageEquiv ℓ 2 (projectiveLineProduct ℂ) n).toEquiv
  have := (h n).1
  exact ⟨Finite.of_equiv _ e.symm, (Nat.card_congr e).le.trans (h n).2⟩

theorem vanishing_line_of_small (c : SmallLineCoordinates ℓ) (h : SmallQuadricBound ℓ) :
    LinearMap.range (swap ℓ - 1) = LinearMap.ker (restrict ℓ) ∧
    LinearMap.ker (restrict ℓ) =
      Submodule.span ℚ_[ℓ] {aVanishingCycle ℓ (generator ℓ (lineCoordinatesOfSmall ℓ c))} ∧
    aVanishingCycle ℓ (generator ℓ (lineCoordinatesOfSmall ℓ c)) ≠ 0 :=
  vanishing_line ℓ (lineCoordinatesOfSmall ℓ c) (quadricBound_of_small ℓ h)

end HodgeConjecture.QuadricEtale
