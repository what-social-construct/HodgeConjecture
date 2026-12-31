import HodgeConjecture.Realization.Etale.FieldPullExact
import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeContinuous

/-!
# Optional comparison with Axiom/Stacks at f56a316

Keep the main build independent of Axiom/Stacks. This file imports its
base-change functor and its derived functor infrastructure. The field
invariance statement is an explicit argument to the last theorem.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.Research.FieldInvariance

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedCategory Opposite
open EtaleCohomology EtaleTate EtaleRuling
open AffineSpaceBaseChange (affine projection structureMap)
open ComplexParameter (base)

attribute [local instance] HasDerivedCategory.standard smallGrothendieck

variable {Y X : Scheme.{0}}

/-- The expression defining Stacks.EtaleCohomology.smallEtalePullbackAb. -/
abbrev pull (p : X ⟶ Y) : smallSheaf Y ⥤ smallSheaf X :=
  (Stacks.EtaleCohomology.smallEtaleBaseChange p).sheafPullback Ab.{1}
    Y.smallEtaleTopology X.smallEtaleTopology

example (p : X ⟶ Y) : pull p = inverseImage p := rfl

/-- Stacks uses the total right derived functor even for an exact inverse image. -/
def compare (p : X ⟶ Y) :
    (inverseImage p).rightDerivedFunctorPlus ≅ exactPlus (inverseImage p) :=
  (inverseImage p).rightDerivedFunctorPlusIsoMapDerivedCategoryPlus

/-- The local torsion predicate in the pin, expanded at universe zero. -/
abbrev localTorsion (S : Scheme.{0}) (F : smallSheaf Y) : Prop :=
  ∀ (U : Y.Etale) (x : F.obj.obj (op U)), ∃ R : Sieve U, R ∈ Y.smallEtaleTopology U ∧
    ∀ (V : Y.Etale) (f : V ⟶ U), R f →
      ∃ m : ℕ, (0 < m ∧ IsUnit (m : Γ(S, ⊤))) ∧ m • F.obj.map f.op x = 0

/-- The source isomorphism may be any choice used by the invariance theorem. -/
theorem countable_of_invariance (ℓ : ℕ) [Fact ℓ.Prime]
    (u : ∀ {Y X : Scheme.{0}} (p : X ⟶ Y) (q : ℤ),
      (Plus.singleFunctor (smallSheaf X) q).obj (smallZ X) ≅
        (inverseImage p).rightDerivedFunctorPlus.obj
          ((Plus.singleFunctor (smallSheaf Y) q).obj (smallZ Y)))
    (invariance : ∀ {k K : Type} [Field k] [Field K] [Algebra k K]
      [IsSepClosed k] [IsSepClosed K] {Y X : Scheme.{0}}
      (a : Y ⟶ Spec (.of k)) [QuasiCompact a] [QuasiSeparated a]
      (p : X ⟶ Y) (b : X ⟶ Spec (.of K)),
      IsPullback p b a (Spec.map (CommRingCat.ofHom (algebraMap k K))) →
      ∀ E : Plus (smallSheaf Y),
      (∀ j : ℤ, localTorsion (Spec (.of k)) ((Plus.homologyFunctor (smallSheaf Y) j).obj E)) →
      ∀ q : ℤ, Function.Bijective (fun x : (Plus.singleFunctor _ (-q)).obj (smallZ Y) ⟶ E ↦
        (u p (-q)).hom ≫ (inverseImage p).rightDerivedFunctorPlus.map x)) :
    Countable (smallH ℓ 2 AffinePlaneContraction.space 1) := by
  have := ComplexParameter.base_isSepClosed
  have hs := invariance (k := base) (K := ℂ) (structureMap base) fieldProjection (structureMap ℂ)
      (AffineSpaceBaseChange.isPullback (algebraMap base ℂ)) (derivedRoots (affine base) ℓ 1)
      (rootsHomology_local (affine base) ℓ 1) (-2)
  rw [neg_neg] at hs
  refine space_countable_of_derived_invariance ℓ _ (compare fieldProjection)
    (u fieldProjection 2) ?_
  simpa only [derivedZ, Nat.cast_ofNat] using! hs

end HodgeConjecture.Research.FieldInvariance

#print axioms HodgeConjecture.Research.FieldInvariance.countable_of_invariance
