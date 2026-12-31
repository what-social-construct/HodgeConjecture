-- Load imported proof bodies for the transitive dependency checks.
import HodgeConjecture.MathlibCompat.DeclarationDependencies
import HodgeConjecture.Realization.Etale.PlaneInjection
import HodgeConjecture.Realization.Etale.FieldPullExact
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

open AlgebraicGeometry CategoryTheory

example : IsSepClosed ComplexParameter.base := ComplexParameter.base_isSepClosed

example : IsPullback (AffineSpaceBaseChange.projection (algebraMap ComplexParameter.base ℂ))
    (AffineSpaceBaseChange.structureMap ℂ) (AffineSpaceBaseChange.structureMap ComplexParameter.base)
    (Spec.map (CommRingCat.ofHom (algebraMap ComplexParameter.base ℂ))) :=
  AffineSpaceBaseChange.isPullback _

example : IsAdditiveRetract (smallH ℓ (d + 1) space n)
    (smallH ℓ (d + 1) (AffineSpaceBaseChange.affine ℂ) n ⧸ (fieldPull ℓ (d + 1) n).range) :=
  space_retract_field_quotient ℓ d n

example (h : Countable (smallH ℓ 2 (AffineSpaceBaseChange.affine ℂ) 1 ⧸
    (fieldPull ℓ 2 1).range)) : Countable (smallH ℓ 2 space 1) :=
  space_countable_of_field_quotient ℓ 1 1 h

example (h : Function.Surjective (fieldPull ℓ 2 1)) :
    Subsingleton (smallH ℓ 2 space 1) :=
  space_subsingleton_of_fieldPull ℓ 1 1 h

example (h : Function.Surjective (fieldPull ℓ 2 1)) : Countable (smallH ℓ 2 space 1) :=
  space_countable_of_fieldPull ℓ h

example (h : Function.Surjective (fieldPull ℓ 2 1)) : Function.Injective f :=
  planeComparison_injective_of_countable ℓ f (space_countable_of_fieldPull ℓ h)

example (h : Function.Surjective (fieldPull ℓ 2 1)) : Function.Bijective (kummerPair ℓ n) :=
  kummerPair_bijective_of_space_countable ℓ (space_countable_of_fieldPull ℓ h) n

open EtaleCohomology DerivedCategory
open AffineSpaceBaseChange (affine projection)
open ComplexParameter (base)
attribute [local instance] HasDerivedCategory.standard

-- At q = −2 the source in the upstream formula single(−q) is in degree 2.
example (X : Scheme.{0}) : smallH ℓ 2 X 1 ≃
    ((Plus.singleFunctor (smallSheaf X) (-(-2 : ℤ))).obj (smallZ X) ⟶
      (Plus.singleFunctor (smallSheaf X) 0).obj (smallMu ℓ 1 X)) :=
  smallPlusEquiv X ℓ 2 1

-- The earlier general comparison has two additional inputs.
example (L : Plus (smallSheaf (affine base)) ⥤ Plus (smallSheaf (affine ℂ)))
    (eZ : derivedZ (affine ℂ) 2 ≅ L.obj (derivedZ (affine base) 2))
    (eF : L.obj (derivedRoots (affine base) ℓ 1) ≅ derivedRoots (affine ℂ) ℓ 1)
    (hs : Function.Bijective
      (fun a : derivedZ (affine base) 2 ⟶ derivedRoots (affine base) ℓ 1 ↦ eZ.hom ≫ L.map a))
    (comm : ∀ a, smallPlusEquiv (affine ℂ) ℓ 2 1 (fieldPull ℓ 2 1 a) =
      eZ.hom ≫ L.map (smallPlusEquiv (affine base) ℓ 2 1 a) ≫ eF.hom) :
    Countable (smallH ℓ 2 space 1) :=
  space_countable_of_fieldPull ℓ (smallPull_surjective_of_derived
    (projection (algebraMap base ℂ)) ℓ 2 1 L eZ eF hs.surjective comm)

-- This input only asks about the exact inverse image on a single Hom group.
example (h : Function.Surjective
    (fun a : derivedZ (affine base) 2 ⟶ derivedRoots (affine base) ℓ 1 ↦
      (exactPlus (inverseImage fieldProjection)).map a)) :
    Countable (smallH ℓ 2 space 1) :=
  space_countable_of_exactPlus ℓ h

example (h : Function.Surjective
    (fun a : derivedZ (affine base) 2 ⟶ derivedRoots (affine base) ℓ 1 ↦
      (exactPlus (inverseImage fieldProjection)).map a)) : Function.Injective f :=
  planeComparison_injective_of_countable ℓ f (space_countable_of_exactPlus ℓ h)

example (L : Plus (smallSheaf (affine base)) ⥤ Plus (smallSheaf (affine ℂ)))
    (e : L ≅ exactPlus (inverseImage fieldProjection))
    (u : derivedZ (affine ℂ) 2 ≅ L.obj (derivedZ (affine base) 2))
    (hs : Function.Bijective
      (fun a : derivedZ (affine base) 2 ⟶ derivedRoots (affine base) ℓ 1 ↦ u.hom ≫ L.map a)) :
    Function.Bijective (kummerPair ℓ n) :=
  kummerPair_bijective_of_space_countable ℓ
    (space_countable_of_derived_invariance ℓ L e u hs) n

end

open Lean Elab Command in
run_cmd do
  let env ← Lean.getEnv
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  for decl in [
      `HodgeConjecture.EtaleCohomology.smallGenerator,
      `HodgeConjecture.EtaleCohomology.bigSmall_apply_smallGenerator,
      `HodgeConjecture.EtaleCohomology.smallGenerator_bijective,
      `HodgeConjecture.EtaleCohomology.freeSections_pull,
      `HodgeConjecture.EtaleCohomology.changeSite,
      `HodgeConjecture.EtaleCohomology.changeSite_preservesFiniteLimits,
      `HodgeConjecture.EtaleCohomology.changeSite_flat,
      `HodgeConjecture.EtaleCohomology.changeProjection,
      `HodgeConjecture.EtaleCohomology.changeSite_continuous,
      `HodgeConjecture.EtaleCohomology.inverseImage,
      `HodgeConjecture.EtaleCohomology.inverseImageAdj,
      `HodgeConjecture.EtaleCohomology.inverseImage_preservesFiniteColimits,
      `HodgeConjecture.EtaleCohomology.inverseImage_additive,
      `HodgeConjecture.EtaleCohomology.inverseImage_preservesFiniteLimits,
      `HodgeConjecture.EtaleCohomology.pullSections,
      `HodgeConjecture.EtaleCohomology.pullSections_app,
      `HodgeConjecture.EtaleCohomology.pullSections_naturality,
      `HodgeConjecture.EtaleCohomology.restrictionPull,
      `HodgeConjecture.EtaleCohomology.restrictionPull_adj,
      `HodgeConjecture.EtaleCohomology.terminalChart,
      `HodgeConjecture.EtaleCohomology.constAb,
      `HodgeConjecture.EtaleCohomology.constantSections,
      `HodgeConjecture.EtaleCohomology.constantSections_comp,
      `HodgeConjecture.EtaleCohomology.terminalChange,
      `HodgeConjecture.EtaleCohomology.terminalChange_projection,
      `HodgeConjecture.EtaleCohomology.changePush,
      `HodgeConjecture.EtaleCohomology.constantPullEquiv,
      `HodgeConjecture.EtaleCohomology.constantPullEquiv_apply,
      `HodgeConjecture.EtaleCohomology.constantPullEquiv_comp,
      `HodgeConjecture.EtaleCohomology.constantPull,
      `HodgeConjecture.EtaleCohomology.constantPull_comp,
      `HodgeConjecture.EtaleCohomology.extPull_square,
      `HodgeConjecture.EtaleCohomology.extPull_surjective,
      `HodgeConjecture.EtaleCohomology.constantSections_pull,
      `HodgeConjecture.EtaleCohomology.constantZPull,
      `HodgeConjecture.EtaleCohomology.generator_pull,
      `HodgeConjecture.EtaleCohomology.bigSmall_pull,
      `HodgeConjecture.EtaleCohomology.bigPull_surjective,
      `HodgeConjecture.EtaleCohomology.root_local,
      `HodgeConjecture.EtaleCohomology.root_neighborhood,
      `HodgeConjecture.EtaleCohomology.root_injective,
      `HodgeConjecture.EtaleCohomology.rootConstants,
      `HodgeConjecture.EtaleCohomology.rootConstants_isIso,
      `HodgeConjecture.EtaleCohomology.sheafifySections,
      `HodgeConjecture.EtaleCohomology.rootGroup,
      `HodgeConjecture.EtaleCohomology.rootComparison,
      `HodgeConjecture.EtaleCohomology.rootComparison_section,
      `HodgeConjecture.EtaleCohomology.rootComparison_pull,
      `HodgeConjecture.EtaleCohomology.rootComparison_isIso,
      `HodgeConjecture.EtaleCohomology.restrictionPull_mu,
      `HodgeConjecture.EtaleRuling.exactPlus,
      `HodgeConjecture.EtaleRuling.exactPlusCompιIso,
      `HodgeConjecture.EtaleRuling.mapExactFunctor_surjective_of_derived,
      `HodgeConjecture.EtaleRuling.mapExactFunctor_surjective_of_plus,
      `HodgeConjecture.EtaleRuling.muPull,
      `HodgeConjecture.EtaleRuling.smallPull_eq,
      `HodgeConjecture.EtaleRuling.muPull_isIso,
      `HodgeConjecture.EtaleRuling.smallPull_surjective_of_exactPlus,
      `HodgeConjecture.EtaleRuling.surjective_map_of_iso,
      `HodgeConjecture.EtaleRuling.fieldProjection,
      `HodgeConjecture.EtaleRuling.fieldPull_surjective_of_exactPlus,
      `HodgeConjecture.EtaleRuling.space_countable_of_exactPlus,
      `HodgeConjecture.EtaleRuling.space_countable_of_derived_invariance,
      `HodgeConjecture.EtaleRuling.extPlusEquiv,
      `HodgeConjecture.EtaleRuling.derivedRoots,
      `HodgeConjecture.EtaleRuling.derivedZ,
      `HodgeConjecture.EtaleRuling.smallPlusEquiv,
      `HodgeConjecture.EtaleRuling.rootsHomology,
      `HodgeConjecture.EtaleRuling.rootsHomology_killed,
      `HodgeConjecture.EtaleRuling.rootsHomology_local,
      `HodgeConjecture.EtaleRuling.smallPull_surjective_of_derived,
      `HodgeConjecture.ComplexParameter.base,
      `HodgeConjecture.ComplexParameter.base_countable,
      `HodgeConjecture.ComplexParameter.base_isAlgClosed,
      `HodgeConjecture.ComplexParameter.base_isSepClosed,
      `HodgeConjecture.ComplexParameter.exists_move,
      `HodgeConjecture.AffineSpaceBaseChange.affine,
      `HodgeConjecture.AffineSpaceBaseChange.structureMap,
      `HodgeConjecture.AffineSpaceBaseChange.projection,
      `HodgeConjecture.AffineSpaceBaseChange.isPullback,
      `HodgeConjecture.ConjugateSlices.contract,
      `HodgeConjecture.ConjugateSlices.lift,
      `HodgeConjecture.ConjugateSlices.point,
      `HodgeConjecture.ConjugateSlices.origin,
      `HodgeConjecture.ConjugateSlices.lift_contract_left,
      `HodgeConjecture.ConjugateSlices.lift_contract_right,
      `HodgeConjecture.ConjugateSlices.lift_projection,
      `HodgeConjecture.EtaleRuling.fieldPull,
      `HodgeConjecture.EtaleRuling.sliceDifference,
      `HodgeConjecture.EtaleRuling.fieldPull_le_ker,
      `HodgeConjecture.EtaleRuling.sliceDifference_contract,
      `HodgeConjecture.EtaleRuling.contract_mem_range_iff,
      `HodgeConjecture.EtaleRuling.IsAdditiveRetract,
      `HodgeConjecture.EtaleRuling.space_retract_field_quotient,
      `HodgeConjecture.EtaleRuling.space_countable_of_field_quotient,
      `HodgeConjecture.EtaleRuling.space_subsingleton_of_fieldPull,
      `HodgeConjecture.EtaleRuling.space_countable_of_fieldPull,
      `HodgeConjecture.EtaleRuling.fieldPull_surjective_of_invariance,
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
  let descent := [`HodgeConjecture.ComplexParameter.exists_move,
    `HodgeConjecture.ConjugateSlices.lift_contract_left,
    `HodgeConjecture.ConjugateSlices.lift_contract_right,
    `HodgeConjecture.ConjugateSlices.lift_projection,
    `HodgeConjecture.EtaleRuling.fieldPull_le_ker,
    `HodgeConjecture.EtaleRuling.sliceDifference_contract,
    `HodgeConjecture.EtaleCohomology.point_subsingleton]
  let excluded := inj :: singular :: `HodgeConjecture.EtaleRuling.plane_subsingleton_of_countable ::
    `HodgeConjecture.EtaleRuling.scaleRange_countable_iff :: bounds
  let checks : List (Name × List Name × List Name) := [
    (`HodgeConjecture.EtaleRuling.smallPull_eq,
      [`HodgeConjecture.EtaleCohomology.bigSmall_pull,
       `HodgeConjecture.EtaleCohomology.generator_pull,
       `HodgeConjecture.EtaleCohomology.terminalChange_projection,
       `HodgeConjecture.EtaleCohomology.extPull_square,
       `HodgeConjecture.EtaleTate.stageEquiv], excluded),
    (`HodgeConjecture.EtaleRuling.muPull_isIso,
      [`HodgeConjecture.EtaleCohomology.rootComparison_pull,
       `HodgeConjecture.EtaleCohomology.sheafifySections,
       `HodgeConjecture.EtaleCohomology.rootConstants_isIso,
       `HodgeConjecture.EtaleCohomology.root_neighborhood,
       `HodgeConjecture.EtaleCohomology.root_injective,
       `HodgeConjecture.EtaleCohomology.root_local], excluded),
    (`HodgeConjecture.EtaleRuling.space_countable_of_derived_invariance,
      [`HodgeConjecture.EtaleRuling.surjective_map_of_iso,
       `HodgeConjecture.EtaleRuling.space_countable_of_fieldPull,
       `HodgeConjecture.EtaleRuling.fieldPull_surjective_of_exactPlus,
       `HodgeConjecture.EtaleRuling.smallPull_eq,
       `HodgeConjecture.EtaleRuling.muPull_isIso,
       `HodgeConjecture.EtaleRuling.mapExactFunctor_surjective_of_plus,
       `CategoryTheory.Abelian.Ext.mapExactFunctor_hom,
       `HodgeConjecture.EtaleCohomology.inverseImage_preservesFiniteLimits] ++ descent,
      `HodgeConjecture.EtaleRuling.smallPull_surjective_of_derived ::
        `HodgeConjecture.EtaleRuling.fieldPull_surjective_of_invariance :: excluded),
    (`HodgeConjecture.EtaleRuling.space_countable_of_fieldPull,
      `HodgeConjecture.EtaleRuling.contract_mem_range_iff :: descent, excluded),
    (`HodgeConjecture.EtaleRuling.space_countable_of_field_quotient,
      `HodgeConjecture.EtaleRuling.space_retract_field_quotient :: descent, excluded),
    (`HodgeConjecture.EtaleRuling.fieldPull_surjective_of_invariance,
      [`HodgeConjecture.AffineSpaceBaseChange.isPullback,
       `HodgeConjecture.AffineSpaceBaseChange.structureMap,
       `HodgeConjecture.ComplexParameter.base_isSepClosed], excluded),
    (`HodgeConjecture.EtaleRuling.smallPull_surjective_of_derived,
      [`HodgeConjecture.EtaleRuling.smallPlusEquiv,
       `HodgeConjecture.EtaleRuling.extPlusEquiv,
       `CategoryTheory.Abelian.Ext.homEquiv,
       `DerivedCategory.Plus.singleFunctor], excluded),
    (`HodgeConjecture.EtaleRuling.rootsHomology_local,
      [`HodgeConjecture.EtaleRuling.rootsHomology_killed,
       `HodgeConjecture.EtaleTate.smallMu_killed], excluded),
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
