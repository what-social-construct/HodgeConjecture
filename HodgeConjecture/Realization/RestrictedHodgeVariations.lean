module

public import HodgeConjecture.Realization.GeometricHodgeStatement
public import HodgeConjecture.Realization.Chow.RestrictedResidual

/-!
# Lifting only the combinations of variations of Hodge type

Use the actual holomorphic filtration to read the failure of Hodge type.
A common linear correction to the generators suffices. The tests on the
known classes concern only B, with no type hypothesis on the full cycle map.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GeometricHodge

open AlgebraicGeometry CategoryTheory CommonFixed RestrictedVariations
open SplitChowCorrespondence SplitResidualProbes SplitResidualObstruction

section Filtration

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) (d p : ℕ)
  [SmoothOfRelativeDimension d f]

/-- The complexified Betti space modulo the pulled-back filtration,
viewed over the rationals. -/
abbrev FiltrationQuotient :=
  RationalComplexification.Space (Betti f p) ⧸ ((filtration f d p p).restrictScalars ℚ)

/-- Read the rational class in the filtration quotient before any
proposed cycle map has been specified. -/
def filtrationReading : Betti f p →ₗ[ℚ] FiltrationQuotient f d p :=
  ((filtration f d p p).restrictScalars ℚ).mkQ.comp
    (RationalComplexification.embedding (Betti f p))

theorem ker_filtrationReading :
    LinearMap.ker (filtrationReading f d p) = hodgeClasses f d p := by
  ext z
  rw [LinearMap.mem_ker, filtrationReading, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, hodgeClasses, HodgeFiltration.mem_rationalHodgeClasses_iff]
  rfl

end Filtration

variable {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)} {d p : ℕ}
  [SmoothOfRelativeDimension d f] [IsNoetherian X] [LocallyOfFiniteType f]
  (cl : Chow f d p →ₗ[ℚ] Betti f p)
  {B : Submodule ℚ (Betti f p)}
  (hb : B ≤ LinearMap.range cl) (ht : B ≤ hodgeClasses f d p)

include hb ht

theorem at_iff_restricted_variations {ι : Type*} (T : ι → Module.End ℚ (Betti f p))
    (detect : B.dualAnnihilator ⊓ fixedDual T ≤ (hodgeClasses f d p).dualAnnihilator) :
    At f d p cl ↔ variations T ⊓ hodgeClasses f d p ≤ LinearMap.range cl :=
  le_iff_of_fixed T hb ht detect

/-- One family of corrected directions, even if none of the original
directions is a Hodge class. No Chow action of T is needed. -/
theorem at_iff_corrected_directions {ι : Type*} (T : ι → Module.End ℚ (Betti f p))
    (detect : B.dualAnnihilator ⊓ fixedDual T ≤ (hodgeClasses f d p).dualAnnihilator)
    (δ : ι → Betti f p) (ℓ : ι → Module.Dual ℚ (Betti f p))
    (hT : ∀ i x, T i x = x + ℓ i x • δ i) (hne : ∀ i, ∃ x, ℓ i x ≠ 0)
    (r : FiltrationQuotient f d p →ₗ[ℚ] Betti f p)
    (hr : SectionOn (filtrationReading f d p) r (variations T)) :
    At f d p cl ↔ ∀ i, ∃ z, cl z = correct (filtrationReading f d p) r (δ i) := by
  rw [at_iff_restricted_variations cl hb ht T detect, ← ker_filtrationReading]
  exact le_iff_directions _ r T δ ℓ hT hne hr

/-- Propagate lifts along nonzero pairings between corrected directions.
No path or initial class is required for a correction which vanishes.
Only the corrected differences have to lift to Chow. -/
theorem at_of_reachable_corrections {ι : Type*} (T : ι → Module.End ℚ (Betti f p))
    (detect : B.dualAnnihilator ⊓ fixedDual T ≤ (hodgeClasses f d p).dualAnnihilator)
    (δ : ι → Betti f p) (ℓ : ι → Module.Dual ℚ (Betti f p))
    (hT : ∀ i x, T i x = x + ℓ i x • δ i) (hne : ∀ i, ∃ x, ℓ i x ≠ 0)
    (r : FiltrationQuotient f d p →ₗ[ℚ] Betti f p)
    (hr : SectionOn (filtrationReading f d p) r (variations T))
    (P : ι → Module.End ℚ (Chow f d p))
    (square : ∀ i a, cl (P i a) = cl a + ℓ i (cl a) • correct (filtrationReading f d p) r (δ i))
    (reach : ∀ j, correct (filtrationReading f d p) r (δ j) ≠ 0 →
      ∃ i a, ℓ i (cl a) ≠ 0 ∧ Relation.ReflTransGen
        (fun b c ↦ ℓ c (correct (filtrationReading f d p) r (δ b)) ≠ 0) i j) :
    At f d p cl := by
  apply (at_iff_corrected_directions cl hb ht T detect δ ℓ hT hne r hr).mpr
  let v := fun i ↦ correct (filtrationReading f d p) r (δ i)
  let U : ι → Module.End ℚ (Betti f p) := fun i ↦ 1 + (ℓ i).smulRight (v i)
  have hU : ∀ i x, U i x = x + ℓ i x • v i := fun _ _ ↦ rfl
  have stable : ∀ i, ∀ x ∈ LinearMap.range cl, U i x ∈ LinearMap.range cl := by
    rintro i _ ⟨a, rfl⟩
    exact ⟨P i a, square i a⟩
  intro j
  change v j ∈ LinearMap.range cl
  by_cases hj : v j = 0
  · rw [hj]
    exact Submodule.zero_mem _
  obtain ⟨i, a, ha, path⟩ := reach j hj
  have hi : v i ∈ LinearMap.range cl := direction_mem U v ℓ hU stable ⟨a, rfl⟩ ha
  exact direction_of_path U v ℓ hU stable hi path

variable (K : Type) [Field K] {I : Type} [Fintype I] [DecidableEq I]
  (L : EndAlgebra K I →ₗ[ℚ] Betti f p)
  (cover : hodgeClasses f d p ≤ B ⊔ (residual K I).map L)

include cover

/-- A single factor through the actual filtration readings must work
simultaneously on all off-diagonal edges. -/
theorem at_iff_edge_factor :
    At f d p cl ↔
      ∃ g : FiltrationQuotient f d p →ₗ[ℚ] Betti f p ⧸ LinearMap.range cl,
        ∀ i j : I, i ≠ j → obstruction K cl L (edge K i j) =
          g (filtrationReading f d p (L (edge K i j))) := by
  refine (le_iff_of_cover cover hb ht).trans ?_
  rw [← ker_filtrationReading]
  exact le_iff_edge_factor K cl L _

/-- The ordinary off-diagonal test becomes exact after correction. -/
theorem at_iff_corrected_edges (r : FiltrationQuotient f d p →ₗ[ℚ] Betti f p)
    (hr : SectionOn (filtrationReading f d p) r ((residual K I).map L)) :
    At f d p cl ↔ Vanishes K cl ((correct (filtrationReading f d p) r).comp L) := by
  refine (le_iff_of_cover cover hb ht).trans ?_
  rw [← ker_filtrationReading]
  exact le_iff_corrected_edges K cl L _ r hr

/-- The corrected obstruction need only be invariant under a chosen
family of diagonal actions separating the labels. -/
theorem at_iff_corrected_invariance {ι : Type*} (t : ι → I → ℚˣ)
    (sep : Function.Injective (fun i s ↦ t s i))
    (r : FiltrationQuotient f d p →ₗ[ℚ] Betti f p)
    (hr : SectionOn (filtrationReading f d p) r ((residual K I).map L)) :
    At f d p cl ↔
      let F := obstruction K cl ((correct (filtrationReading f d p) r).comp L)
      ∀ s x, F (SplitCommonFixed.action K t s x) = F x :=
  (at_iff_corrected_edges cl hb ht K L cover r hr).trans
    (vanishes_iff_separating_actions K cl _ t sep)

end HodgeConjecture.GeometricHodge
