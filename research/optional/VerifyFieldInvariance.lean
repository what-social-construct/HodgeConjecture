import FieldInvariance
import HodgeConjecture.Realization.Etale.PlaneInjection
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.SeparablyClosedFieldInvariance
import Lean.Util.CollectAxioms

/-!
# Optional audit of field invariance and the two ruling classes

This check requires the full proof of Stacks Tag 0F0B(1) from Axiom/Stacks
at f56a316ddf7a930906d88b78d6f9a2668cffd0cf. Build the adjacent
`FieldInvariance.lean` as module `FieldInvariance` before running this file.
The final audit rejects any extra axiom in the upstream or local proof chain.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.Research.FieldInvariance

open EtaleCohomology EtaleTate EtaleRuling QuadricEtale

attribute [local instance] smallGrothendieck

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Specialize field invariance to the single group needed by the slice argument. -/
theorem space_countable : Countable (smallH ℓ 2 AffinePlaneContraction.space 1) := by
  refine countable_of_invariance ℓ
    (fun {Y X} p q ↦ @Stacks.EtaleCohomology.singleConstantZPullbackIso X Y p q) ?_
  intro k K _ _ _ _ _ Y X a _ _ p b sq E hE q
  exact Stacks.EtaleCohomology.bijective_etaleCohomology_pullback_of_isSepClosed
    (k := k) (K := K) a p b sq E hE q

/-- Injectivity in degree two on the complex affine plane. -/
theorem plane_injective : Function.Injective (planeComparison ℓ) :=
  planeComparison_injective_of_countable ℓ _ (space_countable ℓ)

/-- The two Kummer ruling classes give coordinates at every finite level. -/
theorem kummer_bijective (n : ℕ) : Function.Bijective (kummerPair ℓ n) :=
  kummerPair_bijective_of_space_countable ℓ (space_countable ℓ) n

end HodgeConjecture.Research.FieldInvariance

end

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  for decl in [
      `Stacks.EtaleCohomology.singleConstantZPullbackIso,
      `Stacks.EtaleCohomology.bijective_etaleCohomology_pullback_of_isSepClosed,
      `HodgeConjecture.Research.FieldInvariance.countable_of_invariance,
      `HodgeConjecture.Research.FieldInvariance.space_countable,
      `HodgeConjecture.Research.FieldInvariance.plane_injective,
      `HodgeConjecture.Research.FieldInvariance.kummer_bijective] do
    unless (env.find? decl).isSome do throwError "Missing declaration {decl}"
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless permitted.contains ax do throwError "Unexpected axiom {ax} in {decl}"
    logInfo m!"PASS {decl} with {axioms.toList}"
