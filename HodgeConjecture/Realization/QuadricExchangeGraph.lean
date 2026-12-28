module

public import HodgeConjecture.Correspondence.GraphChowAlgebra
public import HodgeConjecture.Cycles.ProjectiveLineProductGenericDegree
public import HodgeConjecture.Geometry.ProjectiveLineProper
public import HodgeConjecture.Realization.Betti.ProjectiveLineProductSwap

/-!
# The two graphs of the quadric factor exchange

The diagonal and the graph of the exchange are actual degree-two cycles
on the scheme product of the quadric with itself. Their images in the
graph Chow algebra satisfy the order-two relation. Nontriviality of the
scheme automorphism alone gives no independence modulo rational equivalence.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricExchangeGraph

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeCorrespondence SchemeCycles
open ProjectiveLineProductGraph ProjectiveLineProductBetti

abbrev f := projectiveLineProductStructureMorphism ℂ

/-- The structural square for the exchange is built into the deck transformation. -/
def exchange : DeckTransformation f :=
  CategoryTheory.Aut.of <| Over.isoMk swapScheme swapScheme_over

theorem exchange_hom : exchange.toSchemeHom = swapScheme.hom := rfl

theorem exchange_sq : exchange ^ 2 = 1 := by
  rw [pow_two]
  apply CategoryTheory.Aut.hom_ext
  apply Over.OverMorphism.ext
  exact swapScheme_comp

theorem exchange_ne_one : exchange ≠ 1 := by
  intro h
  have he : swapScheme.hom = 𝟙 _ := congrArg (fun g : DeckTransformation f ↦ g.toSchemeHom) h
  have hs := swap_first
  change (SchemeBetti.pullback swapScheme.hom swapScheme_over 2) firstClass = secondClass at hs
  simp only [he, SchemeBetti.pullback_id] at hs
  change firstClass = secondClass at hs
  exact lineGenerator_ne_zero
    (firstProbe_firstClass.symm.trans ((congrArg firstProbe hs).trans firstProbe_secondClass))

instance pair_locallyOfFiniteType : LocallyOfFiniteType (graphPairStructure ℂ f (𝟙 _)) := by
  unfold graphPairStructure
  infer_instance

instance pair_isNoetherian : IsNoetherian (pullback f f) where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f f)
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (pullback.fst f f)

theorem degree_two : graphChowDimension ℂ f (𝟙 _) = 2 := by
  unfold graphChowDimension
  simpa only [Category.comp_id, f, ProjectiveLineProductChow.dimensionFunction] using
    ProjectiveLineProductChow.generic_degree_two ℂ

def diagonalCycle := gradedGraphCycle ℂ f (𝟙 _) 1

def exchangeCycle := gradedGraphCycle ℂ f (𝟙 _) exchange

def diagonalClass := graphChowClass ℂ f (𝟙 _) 1

def exchangeClass := graphChowClass ℂ f (𝟙 _) exchange

theorem class_diagonalCycle :
    rationalClassMap _ _ diagonalCycle = diagonalClass := rfl

theorem class_exchangeCycle :
    rationalClassMap _ _ exchangeCycle = exchangeClass := rfl

theorem generator_sq : graphChowGenerator ℂ f (𝟙 _) exchange ^ 2 = 1 := by
  rw [pow_two, graphChowGenerator_mul, ← pow_two, exchange_sq, graphChowGenerator_one]

theorem generator_realizes :
    graphChowRealization ℂ f (𝟙 _) (graphChowGenerator ℂ f (𝟙 _) exchange) = exchangeClass :=
  graphChowRealization_generator ℂ f (𝟙 _) exchange

end HodgeConjecture.QuadricExchangeGraph
