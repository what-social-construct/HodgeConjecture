module

public import HodgeConjecture.Geometry.DiagonalTestCurve
public import HodgeConjecture.Realization.Betti.Examples.ProjectiveLineCanonicalPoints
public import HodgeConjecture.Realization.Betti.ProjectiveLineResidueSign
public import HodgeConjecture.Realization.ToricLineTest
public import HodgeConjecture.Realization.ToricOrientationSign
public import HodgeConjecture.Realization.ToricProbeSigns

/-!
# Transpose on the compactified test curves

On these particular curves the toric transpose is projective inversion.
Consequently every degree-two negative class restricts to zero.
A nonzero intersection of the generic orientation with any such curve
rules out the negative sign on a covered overlap.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

namespace HodgeConjecture.DiagonalTestCurve

open AlgebraicGeometry CategoryTheory DiagonalToric SingularCochains
open ToricSupportedComparison ProjectiveLineComplexPoints

variable {I : Type} [DecidableEq I] {i j : I} (hij : i ≠ j)

theorem intertwines :
    curve hij ≫ transpose ℂ = ProjectiveLineResidueSign.swap ≫ curve hij := by
  apply (projectiveLineOpenCover ℂ).hom_ext
  rintro ⟨a⟩
  cases a
  · change projectiveLineXChart ℂ ≫ curve hij ≫ _ =
      projectiveLineXChart ℂ ≫ ProjectiveLineResidueSign.swap ≫ _
    rw [x_curve_assoc, ProjectiveLineResidueSign.x_swap_assoc, y_curve]
  · change projectiveLineYChart ℂ ≫ curve hij ≫ _ =
      projectiveLineYChart ℂ ≫ ProjectiveLineResidueSign.swap ≫ _
    rw [y_curve_assoc, transpose_twice, Category.comp_id,
      ProjectiveLineResidueSign.y_swap_assoc, x_curve]

def analytic : ProjectiveLineReciprocal.space ⟶ SingularSupports.space (DiagonalToric.Point I) :=
  TopCat.ofHom ⟨Scheme.ComplexPoints.map (curve hij) (curve_over hij) ∘ canonicalHomeomorph,
    (Scheme.ComplexPoints.continuous_map (curve hij) (curve_over hij)).comp
      canonicalHomeomorph.continuous⟩

/-- The diagonal coordinate on this chart recovers the affine parameter. -/
theorem chartMap_mono : Mono (chartMap hij) := by
  let s := ProjectiveToric.generator DiagonalWeights.weight (i,j)
  let φ := MonomialChart.evaluateAway (DiagonalToric.grades ℂ I) (entry ℂ i j)
    (evaluate i) (evaluate_forward hij)
  have hs : Function.Surjective (evaluate i) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a, rfl⟩ := hp
      obtain ⟨b, rfl⟩ := hq
      exact ⟨a + b, map_add _ _ _⟩
    | monomial n c =>
      refine ⟨AddMonoidAlgebra.single 0 c * entry ℂ i i ^ n, ?_⟩
      rw [map_mul, evaluate_single, map_pow, evaluate_diagonal]
      simp [Polynomial.C_mul_X_pow_eq_monomial]
  have hl : Function.Surjective φ := by
    intro p
    obtain ⟨a, rfl⟩ := hs p
    exact ⟨MonomialChart.normalize (ProjectiveToric.degree DiagonalWeights.weight) ℂ s rfl a,
      MonomialChart.lift_normalize (ProjectiveToric.degree DiagonalWeights.weight) ℂ s rfl
        (evaluate i) (evaluate_forward hij) a⟩
  let _ : IsClosedImmersion (Spec.map (CommRingCat.ofHom φ)) :=
    IsClosedImmersion.spec_of_surjective _ hl
  change Mono (Spec.map (CommRingCat.ofHom φ) ≫
    Proj.awayι _ _ (entry_mem ℂ i j) Nat.zero_lt_one)
  infer_instance

theorem analytic_finite_injective :
    Function.Injective (fun z ↦ analytic hij (finite z)) := by
  intro z t he
  have hh := congrArg Scheme.ComplexPoints.hom he
  change (affineMorphism (AffineLineComplexPoints.evalPoint z) ≫ projectiveLineXChart ℂ) ≫
    curve hij = (affineMorphism (AffineLineComplexPoints.evalPoint t) ≫ projectiveLineXChart ℂ) ≫
      curve hij at hh
  rw [Category.assoc, Category.assoc, x_curve] at hh
  let _ := chartMap_mono hij
  have heq := affineMorphism_injective ((cancel_mono (chartMap hij)).mp hh)
  exact finite_injective (congrArg xChart heq)

theorem analytic_swap :
    analytic hij ≫ swap I = ProjectiveLineReciprocal.reciprocalMap ≫ analytic hij := by
  ext p : 1
  apply Scheme.ComplexPoints.ext
  change (schemeMorphism p ≫ curve hij) ≫ transpose ℂ =
    schemeMorphism (ProjectiveLineReciprocal.reciprocalMap p) ≫ curve hij
  rw [ProjectiveLineResidueSign.reciprocal_is_swap, Category.assoc, Category.assoc, intertwines]
  rfl

theorem pullback_swap (u : Betti I 2) :
    cohomologyPullback (analytic hij) 2 (cohomologyPullback (swap I) 2 u) =
      cohomologyPullback (analytic hij) 2 u :=
  ToricLineTest.pullback_swap _ (analytic_swap hij) u

/-- An unconditional restriction on every negative class in the toric model. -/
theorem pullback_negative {u : Betti I 2} (hu : cohomologyPullback (swap I) 2 u = -u) :
    cohomologyPullback (analytic hij) 2 u = 0 := by
  have hh := pullback_swap hij u
  rw [hu, map_neg] at hh
  have he := congrArg ProjectiveLineBettiCohomology.h2Equiv hh
  rw [map_neg] at he
  apply ProjectiveLineBettiCohomology.h2Equiv.injective
  rw [map_zero]
  exact neg_eq_self.mp he

end HodgeConjecture.DiagonalTestCurve

namespace HodgeConjecture.ToricSupportedComparison

open AlgebraicGeometry DiagonalToric SchemeCycles AmbientCycleClass SingularCochains
open DiagonalTestCurve

attribute [local instance] toric_noetherian

variable {I : Type} [DecidableEq I] [Fintype I]
  (δ : DimensionFunction (variety ℂ I)) (n : ℤ)
  (τ : Representatives (toricBase I) δ n 2)
  (h : HasResidues (toricBase I) δ n 1 τ)
  {F : Set (variety ℚ I)} (hF : IsClosed F)
  [IrreducibleSpace (supportIdeal hF).subscheme]
  (hn : n = DimensionFunction.comapClosedImmersion δ (supportIdeal hF).subschemeι
    (genericPoint (supportIdeal hF).subscheme))
  (hB : IsClosed (over (DiagonalToric.transpose ℚ '' F)))
  (hd : Disjoint (over F) (over (DiagonalToric.transpose ℚ '' F)))
  (hs : SpansAt δ n 1 τ hF hB hd)
  {i j : I} (hij : i ≠ j)

local notation "Ω" => fundamentalLift δ n 1 τ hF hn
local notation "α" => SingularSupports.forget _ (over F) 2 Ω

include h hB hd hs in
theorem no_minus_of_curve
    (hp : cohomologyPullback (analytic hij) 2 α ≠ 0) : supportedMinus F 2 = ⊥ := by
  by_contra hne
  have hz := ((supportedMinus_iff_sum δ n 1 τ h hF hn hB hd hs).mp hne).2
  rw [sum_boundary_iff] at hz
  exact hp (pullback_negative hij hz)

include h hs in
/-- If the two opposite supports actually have a common nonzero class,
the curve test determines the sign of the fundamental class itself. -/
theorem fixed_of_curve
    (hp : cohomologyPullback (analytic hij) 2 α ≠ 0)
    (hne : LinearMap.range (SingularSupports.projectedResidue _
      (isClosed_over hF) hB hd 1) ≠ ⊥) :
    cohomologyPullback (swap I) 2 α = α := by
  have hm := no_minus_of_curve δ n τ h hF hn hB hd hs hij hp
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let e := projectedResidueSignEquiv (isClosed_over hF) hB hd 1
  obtain ⟨⟨a,b⟩, hab⟩ := e.symm.surjective ⟨u,hu⟩
  have he : a.val + b.val = u := congrArg Subtype.val hab
  have hb : b.val = 0 := (Submodule.mem_bot ℚ).mp (hm.le b.property)
  rw [hb, add_zero] at he
  have hplus : supportedPlus F 2 ≠ ⊥ := fun hz ↦
    hu0 (he.symm.trans ((Submodule.mem_bot ℚ).mp (hz.le a.property)))
  have hh := ((supportedPlus_iff_difference δ n 1 τ h hF hn hB hd hs).mp hplus).2
  rw [difference_boundary_iff] at hh
  exact hh

include h hB hd hs in
/-- A nonzero intersection number at the level of the supported point
orientation, allowing a complement boundary correction. -/
theorem no_minus_of_point_intersection
    {G : Set ProjectiveLineComplexPoints.Point} (hg : analytic hij ⁻¹' over F ⊆ G)
    {p : ProjectiveLineComplexPoints.Point} (hp : p ∈ G) {d : ℚ} (hd₀ : d ≠ 0)
    (he : SingularSupportsPullback.pullback (analytic hij) hg 2 Ω - d • ToricLineTest.pointClass hp ∈
      LinearMap.range (SingularSupports.residue _ G 1)) : supportedMinus F 2 = ⊥ :=
  no_minus_of_curve δ n τ h hF hn hB hd hs hij
    (ToricLineTest.pullback_ne_zero_of_point_mod_residue _ hg Ω hp hd₀ he)

end HodgeConjecture.ToricSupportedComparison
