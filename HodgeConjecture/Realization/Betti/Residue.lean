module

public import HodgeConjecture.Realization.Betti.SingularSupports

@[expose] public section

/-!
# The relative boundary on complement classes

Identify the image of the boundary from the actual topological
complement with the kernel of forgetting support.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture

open CategoryTheory

namespace SingularSupports

variable (X : Type) [TopologicalSpace X] (F : Set X) (k : ℕ)

/-- Boundary from the cohomology of the actual complement. -/
def residue : SingularCochains.Cohomology (TopCat.of ↥(Fᶜ)) k →ₗ[ℚ] Supported X F (k + 1) :=
  ((SingularMayerVietoris.chartCohomologyIso (space X) Fᶜ k).inv ≫
    RelativeCochains.connecting (boundary X F) k).hom

theorem exists_residue_iff (z : Supported X F (k + 1)) :
    (∃ b, residue X F k b = z) ↔ forget X F (k + 1) z = 0 := by
  let e := (SingularMayerVietoris.chartCohomologyIso (space X) Fᶜ k).toLinearEquiv
  have he := (RelativeCochains.unionSequence_exact (boundary X F) k).moduleCat_range_eq_ker
  rw [RelativeCochains.unionSequence_f, RelativeCochains.unionSequence_g] at he
  change _ ↔ z ∈ LinearMap.ker (RelativeCochains.forget (boundary X F) (k + 1)).hom
  rw [← he]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨e.symm b, rfl⟩
  · rintro ⟨b, rfl⟩
    exact ⟨e b, congrArg (RelativeCochains.connecting (boundary X F) k) (e.symm_apply_apply b)⟩

end SingularSupports

end HodgeConjecture

end
