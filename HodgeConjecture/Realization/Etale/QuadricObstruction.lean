module

public import HodgeConjecture.Realization.Etale.KummerChart
public import HodgeConjecture.Realization.Etale.PlaneObstruction

/-!
# Detecting the Kummer obstruction on four affine planes

The chart calculation at the prime level implies joint injectivity on
ℓ-primary torsion in H² of the units. This gives an all-level criterion
for membership in the Kummer image. No order bound on H² of the surface
is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleRuling

open AlgebraicGeometry CategoryTheory Opposite EtaleCohomology CategoryTheory.Limits
open EtaleLine

open QuadricEtale EtaleTate

abbrev pQ : quadric ⟶ pt := projectiveLineProductStructureMorphism ℂ

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The joint kernel of restriction to the four planes with μ_(ℓ^n) coefficients. -/
def ChartZeroAt (n : ℕ) (x : (tower ℓ 2 quadric).obj n) : Prop :=
  ∀ i j, stage ℓ 2 (corner i j) n x = 0

theorem kummer_chartZeroAt (n : ℕ) (x : H bigUnits 1 quadric) :
    ChartZeroAt ℓ n (kummer pQ ℓ n x) :=
  fun i j ↦ stage_kummer_zero ℓ n (π₀ ≫ pA) pQ (corner i j) plane_units_first x

/-- Each ruling pullback is in the Kummer image on the surface. -/
theorem kummerPair_obstruction (n : ℕ) (a : ZMod (ℓ ^ n) × ZMod (ℓ ^ n)) :
    kummerObstruction ℓ n quadric (kummerPair ℓ n a) = 0 := by
  have hz : kummerObstruction ℓ n line ((integralHyperplane ℓ).val n) = 0 :=
    (kummerObstruction_zero_iff pL ℓ n _).mpr ⟨hyperplane, rfl⟩
  have he (k : ZMod (ℓ ^ n)) : kummerObstruction ℓ n line
      (EtaleAdic.Tower.multiples (integralHyperplane ℓ) n k) = 0 := by
    rw [EtaleAdic.Tower.multiples_apply, map_nsmul, hz, smul_zero]
  rw [kummerPair, map_add, kummerObstruction_natural, kummerObstruction_natural,
    he, he, map_zero, map_zero, add_zero]

theorem chartZero_iff_obstruction (x : E ℓ 2 quadric) :
    ChartZero ℓ x ↔ kummerObstruction ℓ 1 quadric x = 0 := by
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := (show x ∈ Set.range (kummerPair ℓ 1) by
      rw [range_kummerPair]
      exact h)
    exact kummerPair_obstruction ℓ 1 a
  · intro h
    obtain ⟨a, rfl⟩ := (kummerObstruction_zero_iff pQ ℓ 1 x).mp h
    exact kummer_chartZeroAt ℓ 1 a

/-- The four chart restrictions detect ℓ-torsion in H² of the units. -/
theorem detect_prime_torsion (z : H bigUnits 2 quadric) (hz : ℓ • z = 0)
    (h : ∀ i j, ((cohomology 2).obj bigUnits).map (corner i j).op z = 0) : z = 0 := by
  obtain ⟨x, rfl⟩ := (exists_kummerObstruction_iff pQ ℓ 1 z).mpr (by rwa [pow_one])
  apply (chartZero_iff_obstruction ℓ x).mp
  intro i j
  have he := h i j
  rw [← kummerObstruction_natural] at he
  obtain ⟨a, ha⟩ := (kummerObstruction_zero_iff (π₀ ≫ pA) ℓ 1 _).mp he
  rw [plane_units_first.elim a 0, map_zero] at ha
  exact ha.symm

/-- Joint injectivity on the ℓ-primary subgroup follows by induction on the exponent. -/
theorem detect_torsion (n : ℕ) (z : H bigUnits 2 quadric) (hz : (ℓ ^ n : ℕ) • z = 0)
    (h : ∀ i j, ((cohomology 2).obj bigUnits).map (corner i j).op z = 0) : z = 0 := by
  induction n generalizing z with
  | zero => simpa only [pow_zero, one_smul] using hz
  | succ n ih =>
    apply detect_prime_torsion ℓ z _ h
    apply ih
    · rwa [← mul_smul, ← pow_succ]
    · intro i j
      rw [map_nsmul, h, smul_zero]

theorem chartZeroAt_iff_obstruction (n : ℕ) (x : (tower ℓ 2 quadric).obj n) :
    ChartZeroAt ℓ n x ↔ kummerObstruction ℓ n quadric x = 0 := by
  constructor
  · intro h
    apply detect_torsion ℓ n _ ((exists_kummerObstruction_iff pQ ℓ n _).mp ⟨x, rfl⟩)
    intro i j
    rw [← kummerObstruction_natural, h, map_zero]
  · intro h
    obtain ⟨a, rfl⟩ := (kummerObstruction_zero_iff pQ ℓ n x).mp h
    exact kummer_chartZeroAt ℓ n a

theorem chartZeroAt_iff_kummer (n : ℕ) (x : (tower ℓ 2 quadric).obj n) :
    ChartZeroAt ℓ n x ↔ ∃ a, kummer pQ ℓ n a = x :=
  (chartZeroAt_iff_obstruction ℓ n x).trans (kummerObstruction_zero_iff pQ ℓ n x)

/-- A formulation of the open surface estimate entirely on the quadric. -/
theorem primeBound_iff_torsion_free :
    PrimeQuadricBound ℓ ↔ ∀ z : H bigUnits 2 quadric, ℓ • z = 0 → z = 0 := by
  have he : (∀ x : E ℓ 2 quadric, ChartZero ℓ x) ↔ Function.Surjective (kummer pQ ℓ 1) :=
    forall_congr' fun x ↦ chartZeroAt_iff_kummer ℓ 1 x
  rw [primeBound_iff_chartZero, he, kummer_surjective_iff, pow_one]

end HodgeConjecture.EtaleRuling
