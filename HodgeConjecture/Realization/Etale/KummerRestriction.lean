module

public import HodgeConjecture.Realization.Etale.RelativeLineKernel
public import HodgeConjecture.Realization.Etale.LineKummer

/-!
# Restricting Kummer classes to the affine charts

The obstruction is the map on big-site cohomology induced by the inclusion
of roots in units. Its kernel is stable under every pullback. On a complex
scheme with vanishing first cohomology of units, this kernel is trivial.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleTate

open AlgebraicGeometry CategoryTheory Opposite EtaleCohomology

attribute [local instance] smallGrothendieck grothendieck

variable (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) {X Y : Scheme.{0}}

/-- The coefficient map on the big site, defined even away from complex schemes. -/
def muToUnits : mu ℓ n ⟶ bigUnits :=
  (presheafToSheaf Scheme.etaleTopology Ab.{1}).map (rootsInclusion (ℓ ^ n))

theorem restrict_muToUnits (X : Scheme.{0}) :
    (restrictSmall X).map (muToUnits ℓ n) ≫ (restrictUnitsIso X).hom =
      (restrictMuIso ℓ n X).hom ≫ (kummerSequence X (ℓ ^ n)).f :=
  (restrictSheafifyIso X).hom.naturality (rootsInclusion (ℓ ^ n))

/-- The transported obstruction agrees with the big-site coefficient map. -/
theorem kummerObstruction_eq_map (x : (tower ℓ 2 X).obj n) :
    kummerObstruction ℓ n X x = ((cohomology 2).map (muToUnits ℓ n)).app (op X) x := by
  apply (unitsEquiv₂ X).injective
  rw [unitsEquiv₂_obstruction]
  change Sheaf.H.map (kummerSequence X (ℓ ^ n)).f 2
      (Sheaf.H.map (restrictMuIso ℓ n X).hom 2 (bigSmall X _ 2 x)) =
    Sheaf.H.map (restrictUnitsIso X).hom 2 (bigSmall X _ 2
      (((cohomology 2).map (muToUnits ℓ n)).app (op X) x))
  rw [bigSmall_natural, ← Sheaf.H.map_comp_apply, restrict_muToUnits,
    Sheaf.H.map_comp_apply]
  rfl

theorem kummerObstruction_natural (f : X ⟶ Y) (x : (tower ℓ 2 Y).obj n) :
    kummerObstruction ℓ n X (stage ℓ 2 f n x) =
      ((cohomology 2).obj bigUnits).map f.op (kummerObstruction ℓ n Y x) := by
  rw [kummerObstruction_eq_map, kummerObstruction_eq_map]
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
    (((cohomology 2).map (muToUnits ℓ n)).naturality f.op)) x

/-- The Kummer image is preserved by pullback. -/
theorem stage_kummer_mem (p : X ⟶ Spec (.of ℂ)) (q : Y ⟶ Spec (.of ℂ))
    (f : X ⟶ Y) (x : H bigUnits 1 Y) :
    ∃ y, kummer p ℓ n y = stage ℓ 2 f n (kummer q ℓ n x) := by
  apply (kummerObstruction_zero_iff p ℓ n _).mp
  rw [kummerObstruction_natural,
    (kummerObstruction_zero_iff q ℓ n _).mpr ⟨x, rfl⟩, map_zero]

theorem stage_kummer_zero (p : X ⟶ Spec (.of ℂ)) (q : Y ⟶ Spec (.of ℂ))
    (f : X ⟶ Y) (h : Subsingleton (H bigUnits 1 X)) (x : H bigUnits 1 Y) :
    stage ℓ 2 f n (kummer q ℓ n x) = 0 := by
  obtain ⟨y, hy⟩ := stage_kummer_mem ℓ n p q f x
  rw [← hy, h.elim y 0, map_zero]

end HodgeConjecture.EtaleTate

namespace HodgeConjecture.EtaleLine

open AlgebraicGeometry CategoryTheory EtaleCohomology EtaleTate EtaleRuling

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Every map from the affine line kills the Kummer hyperplane, at every level. -/
theorem hyperplane_chart_zero (n : ℕ) (f : Chart ⟶ line) :
    stage ℓ 2 f n ((integralHyperplane ℓ).val n) = 0 :=
  stage_kummer_zero ℓ n pA (projectiveLineStructureMorphism ℂ).1 f chart_subsingleton hyperplane

theorem hyperplane_mem_lineKernel : (integralHyperplane ℓ).val 1 ∈ lineKernel ℓ :=
  ⟨hyperplane_chart_zero ℓ 1 (projectiveLineXChart ℂ),
   hyperplane_chart_zero ℓ 1 (projectiveLineYChart ℂ)⟩

end HodgeConjecture.EtaleLine
