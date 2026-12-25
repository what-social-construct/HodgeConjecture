module

public import HodgeConjecture.LinearAlgebra.CommonFixed
public import HodgeConjecture.Realization.GeometricHodgeStatement

/-!
# A fixed Hodge target from connected rank-one variations

The requested algebraic inputs are a known subspace, an intertwining
action on Chow and classes with nonzero readings reaching the relevant
directions. No independent lift for every kernel is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GeometricHodge

open AlgebraicGeometry CategoryTheory CommonFixed

variable {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)} {d p : ℕ}
  [SmoothOfRelativeDimension d f] [IsNoetherian X] [LocallyOfFiniteType f]
  (cl : Chow f d p →ₗ[ℚ] Betti f p)

/-- The common fixed tests control coverage. Nonzero pairings and the
Chow action supply the lifts of all variation directions. -/
theorem at_of_reachable_variations {ι : Type*}
    (T : ι → Module.End ℚ (Betti f p)) (δ : ι → Betti f p)
    (ℓ : ι → Module.Dual ℚ (Betti f p))
    (hT : ∀ i x, T i x = x + ℓ i x • δ i)
    (P : ι → Module.End ℚ (Chow f d p)) (square : ∀ i a, cl (P i a) = T i (cl a))
    (reach : ∀ j, ∃ i a, ℓ i (cl a) ≠ 0 ∧
      Relation.ReflTransGen (fun b c ↦ ℓ c (δ b) ≠ 0) i j)
    {B : Submodule ℚ (Betti f p)} (hb : B ≤ LinearMap.range cl)
    (detect : ∀ φ ∈ fixedDual T, (∀ x ∈ B, φ x = 0) →
      ∀ x ∈ hodgeClasses f d p, φ x = 0) :
    At f d p cl := by
  have hc : hodgeClasses f d p ≤ B ⊔ variations T := by
    rw [cover_iff]
    intro φ hφ
    exact (Submodule.mem_dualAnnihilator φ).mpr
      (detect φ hφ.2 ((Submodule.mem_dualAnnihilator φ).mp hφ.1))
  exact hc.trans (sup_le hb (variations_le_range T δ ℓ hT cl P square reach))

end HodgeConjecture.GeometricHodge
