-- Load imported proof bodies for the transitive dependency checks.
import HodgeConjecture.MathlibCompat.DeclarationDependencies
import HodgeConjecture.Realization.Etale.PlaneInjection
import Lean.Util.CollectAxioms

/-! Separation by polynomial slices and injectivity on the plane. -/

set_option autoImplicit false

noncomputable section

open HodgeConjecture EtaleRuling EtaleTate QuadricEtale
open AffinePlaneContraction hiding plane

attribute [local instance] EtaleCohomology.smallGrothendieck

variable (ℓ : ℕ) [Fact ℓ.Prime] (d n : ℕ)

example (s t : ℂ) (hst : s ≠ t) (x y : smallH ℓ (d + 1) plane n) :
    scalePull ℓ (d + 1) n s x = scalePull ℓ (d + 1) n t y ↔ x = 0 ∧ y = 0 :=
  scalePull_eq_iff ℓ d n hst x y

example (x : smallH ℓ (d + 1) plane n) :
    (Set.range fun s : ℂ ↦ scalePull ℓ (d + 1) n s x).Countable ↔ x = 0 :=
  scaleRange_countable_iff ℓ d n x

example (h : Countable (smallH ℓ (d + 1) space 1)) :
    Subsingleton (smallH ℓ (d + 1) plane n) :=
  plane_all_levels_of_countable ℓ d n h

variable (f : smallH ℓ 2 plane 1 →+ SingularAb.planeH2 ℓ)

example : f = planeComparison ℓ := planeComparison_unique ℓ f

example : Function.Injective f ↔ ∀ x : smallH ℓ 2 plane 1,
    ∃ s t : ℂ, s ≠ t ∧ scalePull ℓ 2 1 s x = scalePull ℓ 2 1 t x :=
  planeComparison_injective_iff_collision ℓ f

example : Function.Injective f ↔ ∀ z : EtaleCohomology.H bigUnits 2 plane,
    ℓ • z = 0 → z = 0 :=
  planeComparison_injective_iff_torsion_free ℓ f

example (h : Finite (smallH ℓ 2 space 1)) : Function.Injective (planeComparison ℓ) :=
  planeComparison_injective_of_finite ℓ h

example (h : Countable (smallH ℓ 2 space 1)) : Function.Injective f :=
  planeComparison_injective_of_countable ℓ f h

example (h : Countable (smallH ℓ 2 space 1)) : RationalCorner ℓ :=
  rationalCorner_of_space_countable ℓ h

example (h : Countable (smallH ℓ 2 space 1)) (x : twistedDiagonal ℓ) :
    ∃! c : ℚ_[ℓ], c • twistedGenerator ℓ = x :=
  twisted_line_of_space_countable ℓ h x

example (h : Countable (smallH ℓ 2 space 1)) : PrimeQuadricBound ℓ :=
  primeBound_of_space_countable ℓ h

example (h : Countable (smallH ℓ 2 space 1)) : Function.Bijective (kummerPair ℓ n) :=
  kummerPair_bijective_of_space_countable ℓ h n

end

open Lean Elab Command in
run_cmd do
  let env ← Lean.getEnv
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  for decl in [
      `HodgeConjecture.AffinePlaneContraction.plane,
      `HodgeConjecture.AffinePlaneContraction.space,
      `HodgeConjecture.AffinePlaneContraction.point,
      `HodgeConjecture.AffinePlaneContraction.origin,
      `HodgeConjecture.AffinePlaneContraction.scale,
      `HodgeConjecture.AffinePlaneContraction.slice,
      `HodgeConjecture.AffinePlaneContraction.slice_scale_left,
      `HodgeConjecture.AffinePlaneContraction.slice_scale_right,
      `HodgeConjecture.EtaleRuling.smallPull,
      `HodgeConjecture.EtaleRuling.smallPull_comp,
      `HodgeConjecture.EtaleRuling.smallPull_id,
      `HodgeConjecture.EtaleRuling.scalePull,
      `HodgeConjecture.EtaleRuling.slicePull,
      `HodgeConjecture.EtaleRuling.slicePull_left,
      `HodgeConjecture.EtaleRuling.scalePull_injective,
      `HodgeConjecture.EtaleRuling.slicePull_right,
      `HodgeConjecture.EtaleRuling.scalePull_eq_iff,
      `HodgeConjecture.EtaleRuling.scaleFamily_injective,
      `HodgeConjecture.EtaleRuling.scaleRange_countable_iff,
      `HodgeConjecture.EtaleRuling.plane_subsingleton_of_countable,
      `HodgeConjecture.EtaleRuling.plane_all_levels_of_countable,
      `HodgeConjecture.EtaleRuling.planeComparison,
      `HodgeConjecture.EtaleRuling.planeComparison_unique,
      `HodgeConjecture.EtaleRuling.planeComparison_injective_iff_collision,
      `HodgeConjecture.EtaleRuling.planeComparison_injective_iff_torsion_free,
      `HodgeConjecture.EtaleRuling.planeComparison_injective_of_countable,
      `HodgeConjecture.EtaleRuling.planeComparison_injective_of_finite,
      `HodgeConjecture.EtaleRuling.rationalCorner_of_space_countable,
      `HodgeConjecture.EtaleRuling.twisted_line_of_space_countable,
      `HodgeConjecture.EtaleRuling.primeBound_of_space_countable,
      `HodgeConjecture.EtaleRuling.kummerPair_bijective_of_space_countable] do
    unless (env.find? decl).isSome do throwError "Missing declaration {decl}"
    let axioms ← Lean.collectAxioms decl
    for a in axioms.toList do
      unless permitted.contains a do throwError "Unexpected axiom {a} in {decl}"
    logInfo m!"PASS {decl} with {axioms.toList}"
  for imported in env.header.modules do
    if (`HodgeConjecture).isPrefixOf imported.module then
      unless imported.importAll && imported.hasData do
        throwError "Private bodies unavailable for {imported.module}"
  let bounds := [`HodgeConjecture.EtaleLine.LineBound,
    `HodgeConjecture.QuadricEtale.QuadricBound,
    `HodgeConjecture.QuadricEtale.PrimeQuadricBound,
    `HodgeConjecture.QuadricEtale.SmallQuadricBound]
  let separation := [`HodgeConjecture.AffinePlaneContraction.slice_scale_left,
    `HodgeConjecture.AffinePlaneContraction.slice_scale_right,
    `HodgeConjecture.EtaleRuling.slicePull_left,
    `HodgeConjecture.EtaleRuling.slicePull_right,
    `HodgeConjecture.EtaleRuling.planeIso,
    `HodgeConjecture.EtaleTate.stageEquiv,
    `HodgeConjecture.EtaleCohomology.point_subsingleton,
    `HodgeConjecture.EtaleRuling.scalePull_eq_iff,
    `HodgeConjecture.EtaleRuling.scaleFamily_injective,
    `HodgeConjecture.EtaleRuling.scaleRange_countable_iff]
  let singular := `HodgeConjecture.SingularAb.planeH2_subsingleton
  let inj := `HodgeConjecture.EtaleRuling.planeComparison_injective_of_countable
  let checks : List (Name × List Name × List Name) := [
    (inj, separation ++ [`HodgeConjecture.EtaleRuling.plane_subsingleton_of_countable],
      singular :: bounds),
    (`HodgeConjecture.EtaleRuling.plane_all_levels_of_countable,
      `HodgeConjecture.EtaleTate.smallH_bound :: separation, singular :: bounds),
    (`HodgeConjecture.EtaleRuling.planeComparison_injective_iff_torsion_free,
      [`HodgeConjecture.EtaleRuling.plane_units_first,
       `HodgeConjecture.EtaleTate.kummer_surjective_iff,
       `HodgeConjecture.EtaleRuling.plane_torsion_zero_of_comparison, singular], bounds),
    (`HodgeConjecture.EtaleRuling.twisted_line_of_space_countable,
      [inj, singular, `HodgeConjecture.EtaleRuling.twisted_line_of_plane_comparison,
       `HodgeConjecture.EtaleRuling.not_rationalCorner_iff_chart_orders], bounds),
    -- The surface bound is a proved intermediate result in this last route.
    (`HodgeConjecture.EtaleRuling.kummerPair_bijective_of_space_countable,
      [inj, `HodgeConjecture.EtaleRuling.primeBound_of_space_countable,
       `HodgeConjecture.EtaleRuling.primeBound_of_plane_torsion_free,
       `HodgeConjecture.QuadricEtale.smallQuadricBound_iff_prime,
       `HodgeConjecture.QuadricEtale.kummerPair_bijective], [])]
  for (endpoint, required, excluded) in checks do
    let deps := HodgeConjecture.Research.declarationDependencies env endpoint
    for d in required do
      unless deps.contains d do throwError "Missing dependency {d} for {endpoint}"
    for d in excluded do
      unless (env.find? d).isSome do throwError "Unknown declaration {d}"
      if deps.contains d then throwError "Unexpected dependency {d} for {endpoint}"
    logInfo m!"Verified proof dependencies for {endpoint}"
