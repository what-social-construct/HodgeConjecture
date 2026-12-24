module

public import HodgeConjecture.Realization.Betti.SupportProjector
public import HodgeConjecture.Realization.Betti.ProjectiveLineSupportedPoint
public import HodgeConjecture.Realization.Betti.ProjectiveLineCycleClass

/-!
# Two disjoint supports with the same nonzero absolute class

The two singleton Gysin maps on the projective line both hit the
cover generator. Projection of the union residue onto either point
therefore surjects onto the entire rational degree-two group, even
though the total residue forgets to zero.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ProjectiveLineProjectedResidue

open ProjectiveLineComplexPoints ProjectiveLineBettiCohomology
open ProjectiveLineSupportedPoint

theorem singleton_carries_generator (p : Point) :
    coverGenerator ∈ LinearMap.range (SingularSupports.forget Point {p} 2) :=
  ⟨supportedGysin p (pointUnit p), gysin_pointUnit p⟩

variable {p q : Point} (hpq : p ≠ q)

/-- The complement is the twice-punctured projective line. -/
abbrev projection := SingularSupports.projectedResidue Point
  (show IsClosed ({p} : Set Point) from isClosed_singleton)
  (show IsClosed ({q} : Set Point) from isClosed_singleton)
  (Set.disjoint_singleton.mpr hpq) 1

theorem projection_surjective : Function.Surjective (projection hpq) := by
  intro z
  change z ∈ LinearMap.range (projection hpq)
  rw [projection, ← SingularSupports.inf_range_forget_eq_range_projectedResidue]
  have h : coverGenerator ∈ LinearMap.range (SingularSupports.forget Point {p} 2) ⊓
      LinearMap.range (SingularSupports.forget Point {q} 2) :=
    ⟨singleton_carries_generator p, singleton_carries_generator q⟩
  rw [eq_smul_coverGenerator z]
  exact Submodule.smul_mem _ _ h

theorem projection_algebraic (b : SingularCochains.Cohomology
    (TopCat.of ↥(({p} ∪ {q} : Set Point)ᶜ)) 1) :
    ∃ z, ProjectiveLineBettiCycleClass.cycleClass z = projection hpq b := by
  refine ⟨h2Equiv (projection hpq b) • ProjectiveLineBettiCycleClass.rationalInfinityClass, ?_⟩
  rw [map_smul, ProjectiveLineBettiCycleClass.cycleClass_infinity]
  exact (eq_smul_coverGenerator _).symm

open SingularSupports

/-- Even a linear operator on absolute cohomology agreeing with the
support projector is impossible for this pair. -/
theorem no_absolute_square :
    ¬ ∃ a : Module.End ℚ ProjectiveLineBettiCycleClass.Target,
      a.comp (forget Point ({p} ∪ {q}) 2) =
        (forget Point ({p} ∪ {q}) 2).comp
          (leftProjector Point isClosed_singleton isClosed_singleton
            (Set.disjoint_singleton.mpr hpq) 2) := by
  rintro ⟨a, ha⟩
  obtain ⟨b, hb⟩ := projection_surjective hpq coverGenerator
  have hz := (exists_residue_iff Point ({p} ∪ {q}) 1 _).mp ⟨b, rfl⟩
  have he := LinearMap.congr_fun ha (residue Point ({p} ∪ {q}) 1 b)
  rw [LinearMap.comp_apply, hz, map_zero, LinearMap.comp_apply] at he
  exact coverGenerator_ne_zero (hb.symm.trans
    ((forget_projector_residue Point isClosed_singleton isClosed_singleton
      (Set.disjoint_singleton.mpr hpq) 1 b).symm.trans he.symm))

/-- Modulo the cycle image the same pair passes the projected reading test. -/
theorem readsLeft_mod_cycles :
    ReadsLeft Point isClosed_singleton isClosed_singleton (Set.disjoint_singleton.mpr hpq) 1
      ProjectiveLineBettiCycleClass.cycleClass LinearMap.id := by
  rw [readsLeft_iff]
  rintro _ ⟨b, rfl⟩
  exact projection_algebraic hpq b

end HodgeConjecture.ProjectiveLineProjectedResidue
