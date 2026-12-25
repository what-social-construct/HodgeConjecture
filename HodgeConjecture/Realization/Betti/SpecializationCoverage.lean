module

public import HodgeConjecture.LinearAlgebra.SpecializationCoverage
public import HodgeConjecture.Realization.Betti.SingularHomologyEvaluation

/-!
# Common pullbacks and coverage of singular homology

Specialization is pushforward along a continuous map. Testing the sum
of the kernels requires the same cohomology class to come from each
target. The chosen preimages may differ.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.SingularSpecialization

open CategoryTheory SingularCochains SingularHomologyEvaluation

variable {X Y : TopCat.{0}} {n : ℕ}

theorem descends_iff (s : X ⟶ Y) (z : Cohomology X n) :
    (∃ ψ : Module.Dual ℚ (Homology Y n), ψ.comp (push s n) = evaluation X n z) ↔
      ∃ w, cohomologyPullback s n w = z := by
  constructor
  · rintro ⟨ψ, hψ⟩
    obtain ⟨w, rfl⟩ := (evaluation Y n).surjective ψ
    refine ⟨w, (evaluation X n).injective (LinearMap.ext fun x ↦ ?_)⟩
    exact (natural s n w x).trans (LinearMap.congr_fun hψ x)
  · rintro ⟨w, rfl⟩
    exact ⟨evaluation Y n w, LinearMap.ext fun x ↦ (natural s n w x).symm⟩

variable {B E : Submodule ℚ (Homology X n)}

theorem cover_iff_pullbacks {ι : Type*} {Z : ι → TopCat.{0}} (s : ∀ i, X ⟶ Z i) :
    E ≤ B ⊔ ⨆ i, LinearMap.ker (push (s i) n) ↔
      ∀ z : Cohomology X n, (∀ i, ∃ w, cohomologyPullback (s i) n w = z) →
        (∀ x ∈ B, evaluation X n z x = 0) → ∀ x ∈ E, evaluation X n z x = 0 := by
  rw [SpecializationCoverage.cover_iff_common_descent (F := fun i ↦ Homology (Z i) n)
    (fun i ↦ push (s i) n)]
  constructor
  · intro h z hz
    exact h (evaluation X n z) (fun i ↦ (descends_iff (s i) z).mpr (hz i))
  · intro h φ hφ
    obtain ⟨z, rfl⟩ := (evaluation X n).surjective φ
    exact h z (fun i ↦ (descends_iff (s i) z).mp (hφ i))

theorem cover_iff_pullback (s : X ⟶ Y) :
    E ≤ B ⊔ LinearMap.ker (push s n) ↔
      ∀ z : Cohomology X n, (∃ w, cohomologyPullback s n w = z) →
        (∀ x ∈ B, evaluation X n z x = 0) → ∀ x ∈ E, evaluation X n z x = 0 := by
  simpa using (cover_iff_pullbacks (E := E) (B := B) (Z := fun _ : Unit ↦ Y) (fun _ ↦ s))

end HodgeConjecture.SingularSpecialization
