module

public import HodgeConjecture.Realization.Betti.CochainDualComparison
public import HodgeConjecture.Realization.Betti.SingularCochains

/-!
# Evaluating cohomology on rational singular homology

Use the actual dual cochain comparison and the naturality of homology
under exact dualization. All rational functionals on homology arise
without any finite-dimensional hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.SingularHomologyEvaluation

open CategoryTheory HomologicalComplex Opposite Simplicial SingularCochains

abbrev chains (X : TopCat.{0}) := SingularChainCoordinates.complex (TopCat.toSSet.obj X)
abbrev Homology (X : TopCat.{0}) (n : ℕ) := (chains X).homology n

variable {X Y : TopCat.{0}}

def push (f : X ⟶ Y) (n : ℕ) : Homology X n →ₗ[ℚ] Homology Y n :=
  (homologyMap (SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of ℚ ℚ)) n).hom

def evaluation (X : TopCat.{0}) (n : ℕ) :
    Cohomology X n ≃ₗ[ℚ] Module.Dual ℚ (Homology X n) :=
  ((homologyMapIso (CochainDualComparison.comparisonIso (TopCat.toSSet.obj X)) n).symm ≪≫
    HomCoefficients.dualHomologyIso ℚ ℚ (chains X) n).toLinearEquiv

private theorem dual_naturality {K L : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    (f : K ⟶ L) (n : ℕ) :
    homologyMap (RationalDual.dualMap f) n ≫
      (HomCoefficients.dualHomologyIso ℚ ℚ K n).hom =
    (HomCoefficients.dualHomologyIso ℚ ℚ L n).hom ≫
      RationalDual.functor.map (homologyMap f n).op := by
  let F := HomCoefficients.functor ℚ ℚ
  let g := (opFunctor _ (ComplexShape.down ℕ)).map f.op
  have e : homologyMap (RationalDual.dualMap f) n ≫ (K.op.sc n |>.mapHomologyIso F).hom =
      (L.op.sc n |>.mapHomologyIso F).hom ≫ F.map (homologyMap g n) :=
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor _ (.up ℕ) n).map g) F
  have h : F.map (homologyMap g n) ≫ F.map (K.homologyOp n).hom =
      F.map (L.homologyOp n).hom ≫ F.map (homologyMap f n).op := by
    rw [← F.map_comp, ← F.map_comp, homologyOp_hom_naturality]
  change homologyMap (RationalDual.dualMap f) n ≫
      ((K.op.sc n).mapHomologyIso F).hom ≫ F.map (K.homologyOp n).hom =
    (((L.op.sc n).mapHomologyIso F).hom ≫ F.map (L.homologyOp n).hom) ≫
      F.map (homologyMap f n).op
  rw [← Category.assoc, e, Category.assoc, h, Category.assoc]

theorem natural (f : X ⟶ Y) (n : ℕ) (z : Cohomology Y n) (c : Homology X n) :
    evaluation X n (cohomologyPullback f n z) c = evaluation Y n z (push f n c) := by
  let g := TopCat.toSSet.map f
  let C := CochainDualComparison.comparisonIso
  let d := SSet.chainComplexMap g (ModuleCat.of ℚ ℚ)
  have h : SubcomplexCochains.pullback g ≫ (C _).inv =
      (C _).inv ≫ RationalDual.dualMap d := by
    rw [CochainDualComparison.pullback_eq_dualMap]
    simp [C,d]
  have e := congrArg (fun a ↦ homologyMap a n) h
  simp only [homologyMap_comp] at e
  have h' := congrArg (fun a ↦ a ≫ (HomCoefficients.dualHomologyIso ℚ ℚ (chains X) n).hom) e
  simp only [Category.assoc] at h'
  rw [dual_naturality] at h'
  exact congrArg (fun m ↦ (show Module.Dual ℚ (Homology X n) from m z) c) h'

theorem ext {n : ℕ} {x y : Homology X n}
    (h : ∀ z, evaluation X n z x = evaluation X n z y) : x = y := by
  apply Module.eval_apply_injective ℚ
  apply LinearMap.ext
  intro f
  obtain ⟨z,rfl⟩ := (evaluation X n).surjective f
  exact h z

/-- Only the source needs to be finite-dimensional to represent *every*
functional on cohomology by an actual homology class. -/
def represent (X : TopCat.{0}) (n : ℕ) [FiniteDimensional ℚ (Cohomology X n)] :
    Module.Dual ℚ (Cohomology X n) ≃ₗ[ℚ] Homology X n := by
  have : FiniteDimensional ℚ (Module.Dual ℚ (Homology X n)) :=
    Module.Finite.equiv (evaluation X n)
  have : FiniteDimensional ℚ (Homology X n) := (Module.finite_dual_iff ℚ).mp this
  exact (evaluation X n).dualMap.symm.trans (Module.evalEquiv ℚ (Homology X n)).symm

theorem evaluation_represent (X : TopCat.{0}) (n : ℕ) [FiniteDimensional ℚ (Cohomology X n)]
    (φ : Module.Dual ℚ (Cohomology X n)) (z : Cohomology X n) :
    evaluation X n z (represent X n φ) = φ z := by
  unfold represent
  rw [LinearEquiv.trans_apply, Module.apply_evalEquiv_symm_apply]
  change (evaluation X n).dualMap ((evaluation X n).dualMap.symm φ) z = _
  rw [LinearEquiv.apply_symm_apply]

end HodgeConjecture.SingularHomologyEvaluation

end
