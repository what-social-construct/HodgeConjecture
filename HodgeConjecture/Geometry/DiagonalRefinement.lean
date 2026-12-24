module

public import HodgeConjecture.Geometry.DiagonalTranspose

/-!
# Transporting separation to an equivariant refinement

A smooth replacement is unnecessary for the separation argument.
If one is used, an equivariant morphism to the original projective
model suffices. No properness or injectivity is required here.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.DiagonalToric

open AlgebraicGeometry CategoryTheory ProjectiveToric DiagonalWeights

universe u

variable {k : Type u} [Field k] {I : Type u} [DecidableEq I] {W Y : Scheme.{u}}
  (p : W ⟶ variety k I) (τ : W ⟶ W)

/-- The map on parameters extends to the closure of the image by continuity. -/
theorem mapsTo_closed_image (f : Y ⟶ W) :
    Set.MapsTo p (closure (Set.range f)) (closure (Set.range (f ≫ p))) := by
  apply Set.MapsTo.closure _ p.continuous
  rintro _ ⟨y,rfl⟩
  exact ⟨y,rfl⟩

theorem disjoint_on_refinement (hτ : τ ≫ p = p ≫ transpose k)
    (f g : Y ⟶ W)
    (hd : Disjoint (closure (Set.range (g ≫ p)))
      (transpose k '' closure (Set.range (f ≫ p)))) :
    Disjoint (closure (Set.range g)) (τ '' closure (Set.range f)) := by
  rw [Set.disjoint_left] at hd ⊢
  rintro _ hg ⟨x,hx,rfl⟩
  exact hd (mapsTo_closed_image p g hg)
    ⟨p x,mapsTo_closed_image p f hx,congrArg (fun t : W ⟶ variety k I ↦ t x) hτ.symm⟩

theorem disjoint_on_fixed_refinement [Fintype I] [IrreducibleSpace Y]
    (hτ : τ ≫ p = p ≫ transpose k)
    (b : I) (χ : Multiplicative (Lattice I) →* kˣ) (hχ : χ ≠ 1)
    (T : W ⟶ W) (hT : T ≫ p = p ≫ MonomialAction.act (degree weight)
      (χ.comp (exponent I).toMultiplicative)) (f : Y ⟶ W) (hf : f ≫ T = f) :
    Disjoint (closure (Set.range f)) (τ '' closure (Set.range f)) := by
  apply disjoint_on_refinement p τ hτ f f
  apply disjoint_transpose_of_translation_fixed k b χ hχ
  rw [Category.assoc, ← hT, ← Category.assoc, hf]

end HodgeConjecture.DiagonalToric
