module

public import HodgeConjecture.Realization.Etale.SmallPullExact

/-!
# The derived input for affine field descent

Invariance includes a change of source by an isomorphism and may use an
isomorphic model of derived inverse image. Both disappear upon passing
to surjectivity.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleRuling

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

open EtaleCohomology EtaleTate DerivedCategory
open AffinePlaneContraction (space)
open AffineSpaceBaseChange (affine projection structureMap)
open ComplexParameter (base)

attribute [local instance] HasDerivedCategory.standard smallGrothendieck

theorem surjective_map_of_iso {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (e : F ≅ G) {x y : C} {z : D} (u : z ≅ F.obj x)
    (hs : Function.Surjective (fun a : x ⟶ y ↦ u.hom ≫ F.map a)) :
    Function.Surjective (fun a : x ⟶ y ↦ G.map a) := by
  intro b
  obtain ⟨a, ha⟩ := hs (u.hom ≫ e.hom.app x ≫ b ≫ e.inv.app y)
  replace ha := (cancel_epi u.hom).mp ha
  refine ⟨a, (cancel_epi (e.hom.app x)).mp ?_⟩
  change e.hom.app x ≫ G.map a = _
  rw [← e.hom.naturality, ha]
  simp

abbrev fieldProjection := projection (algebraMap base ℂ)

variable (ℓ : ℕ) [Fact ℓ.Prime] (i n : ℕ)

theorem fieldPull_surjective_of_exactPlus
    (hs : Function.Surjective (fun x : derivedZ (affine base) i ⟶ derivedRoots (affine base) ℓ n ↦
      (exactPlus (inverseImage fieldProjection)).map x)) :
    Function.Surjective (fieldPull ℓ i n) :=
  smallPull_surjective_of_exactPlus fieldProjection ℓ i n (structureMap base) hs

/-- The only required group is the one on affine four-space in degree two
with coefficients μ_ℓ. -/
theorem space_countable_of_exactPlus
    (hs : Function.Surjective (fun x : derivedZ (affine base) 2 ⟶ derivedRoots (affine base) ℓ 1 ↦
      (exactPlus (inverseImage fieldProjection)).map x)) :
    Countable (smallH ℓ 2 space 1) :=
  space_countable_of_fieldPull ℓ (fieldPull_surjective_of_exactPlus ℓ 2 1 hs)

/-- Accept the presentation of the derived map used by Stacks 0F0B(1).
The degree parameter in its source single(−q) is q = −2. -/
theorem space_countable_of_derived_invariance
    (L : Plus (smallSheaf (affine base)) ⥤ Plus (smallSheaf (affine ℂ)))
    (e : L ≅ exactPlus (inverseImage fieldProjection))
    (u : derivedZ (affine ℂ) 2 ≅ L.obj (derivedZ (affine base) 2))
    (hs : Function.Bijective (fun x : derivedZ (affine base) 2 ⟶ derivedRoots (affine base) ℓ 1 ↦
      u.hom ≫ L.map x)) :
    Countable (smallH ℓ 2 space 1) :=
  space_countable_of_exactPlus ℓ (surjective_map_of_iso e u hs.surjective)

end HodgeConjecture.EtaleRuling
