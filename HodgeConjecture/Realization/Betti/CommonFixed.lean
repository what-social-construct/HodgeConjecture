module

public import HodgeConjecture.LinearAlgebra.CommonFixed
public import HodgeConjecture.Realization.Betti.SpecializationCoverage

/-!
# Common invariant classes in singular cohomology

A family of self maps acts on rational singular homology by pushforward
and on rational singular cohomology by pullback. Compare the common
invariants with the classes descending through a family of maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.SingularSpecialization

open CategoryTheory SingularCochains SingularHomologyEvaluation CommonFixed

variable {X : TopCat.{0}} {ι : Type*} {Y : ι → TopCat.{0}} (n : ℕ)
    (m : ι → (X ⟶ X)) (s : ∀ i, X ⟶ Y i)

theorem evaluation_mem_fixedDual (z : Cohomology X n) :
    evaluation X n z ∈ fixedDual (fun i ↦ push (m i) n) ↔
      ∀ i, cohomologyPullback (m i) n z = z := by
  rw [mem_fixedDual]
  refine forall_congr' fun i ↦ ?_
  have he : (evaluation X n z).comp (push (m i) n) =
      evaluation X n (cohomologyPullback (m i) n z) :=
    LinearMap.ext fun x ↦ (natural (m i) n z x).symm
  rw [he, (evaluation X n).injective.eq_iff]

theorem common_fixed_iff :
    fixedDual (fun i ↦ push (m i) n) = (⨅ i, LinearMap.range (push (s i) n).dualMap) ↔
      ∀ z : Cohomology X n, (∀ i, cohomologyPullback (m i) n z = z) ↔
        ∀ i, ∃ w, cohomologyPullback (s i) n w = z := by
  rw [Submodule.ext_iff, (evaluation X n).surjective.forall]
  refine forall_congr' fun z ↦ ?_
  rw [evaluation_mem_fixedDual, Submodule.mem_iInf]
  refine iff_congr Iff.rfl (forall_congr' fun i ↦ ?_)
  exact descends_iff (s i) z

theorem variations_eq_kernels_iff :
    variations (fun i ↦ push (m i) n) = (⨆ i, LinearMap.ker (push (s i) n)) ↔
      ∀ z : Cohomology X n, (∀ i, cohomologyPullback (m i) n z = z) ↔
        ∀ i, ∃ w, cohomologyPullback (s i) n w = z := by
  rw [← fixedDual_eq_pullbacks_iff (F := fun i ↦ Homology (Y i) n)
    (fun i ↦ push (m i) n) (fun i ↦ push (s i) n)]
  exact common_fixed_iff n m s

end HodgeConjecture.SingularSpecialization
