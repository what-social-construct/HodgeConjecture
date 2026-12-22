module

public import HodgeConjecture.Realization.Betti.Clopen
public import HodgeConjecture.Realization.Chow.Clopen

@[expose] public section

/-!
# Gluing cycle classes into the native rational Betti target

The Betti splitting comes from the two analytic open embeddings, independently
of Chow. The only cycle classes supplied here are those on the two pieces,
with values in a common cohomological degree.
-/

set_option autoImplicit false

noncomputable section

namespace HodgeConjecture.ClopenBetti

open AlgebraicGeometry CategoryTheory SchemeCycles ClopenChow

variable {U V Y : Scheme.{0}} [IsNoetherian Y]
  (p : Y ⟶ Spec (.of ℂ)) (δ : DimensionFunction Y)
  (i : U ⟶ Y) (j : V ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
  (h : Set.range i.base = (Set.range j.base)ᶜ) (n : ℤ) (m : ℕ)
  (a : Component δ i n →ₗ[ℚ] SchemeBetti.Cohomology (i ≫ p) m)
  (b : Component δ j n →ₗ[ℚ] SchemeBetti.Cohomology (j ≫ p) m)

/-- The unique map to the original scheme Betti group with the prescribed restrictions. -/
abbrev cycleClass : RationalChowGroup δ n →ₗ[ℚ] SchemeBetti.Cohomology p m :=
  glue δ i j h n (cohomologyEquiv p i j h m) a b

theorem cycleClass_restrict (z : RationalChowGroup δ n) :
    SchemeBetti.pullback (y := p) i rfl m (cycleClass p δ i j h n m a b z) =
      a (rationalChowOpenRestriction δ i n z) ∧
    SchemeBetti.pullback (y := p) j rfl m (cycleClass p δ i j h n m a b z) =
      b (rationalChowOpenRestriction δ j n z) :=
  Prod.ext_iff.mp (glue_restrict δ i j h n (cohomologyEquiv p i j h m) a b z)

theorem cycleClass_unique (L : RationalChowGroup δ n →ₗ[ℚ] SchemeBetti.Cohomology p m)
    (hi : ∀ z, SchemeBetti.pullback (y := p) i rfl m (L z) =
      a (rationalChowOpenRestriction δ i n z))
    (hj : ∀ z, SchemeBetti.pullback (y := p) j rfl m (L z) =
      b (rationalChowOpenRestriction δ j n z)) :
    L = cycleClass p δ i j h n m a b :=
  glue_unique δ i j h n (cohomologyEquiv p i j h m) a b L hi hj

/-- For a clopen inclusion, Betti extension by zero is characterized by its
restrictions to the two pieces. Both pushforward squares use this extension. -/
theorem cycleClass_push [IsClosedImmersion i] [IsClosedImmersion j]
    (x : Component δ i n) (y : Component δ j n) :
    cycleClass p δ i j h n m a b (rationalChowPush δ i n x) =
      (cohomologyEquiv p i j h m).symm (a x, 0) ∧
    cycleClass p δ i j h n m a b (rationalChowPush δ j n y) =
      (cohomologyEquiv p i j h m).symm (0, b y) :=
  ⟨glue_push_left δ i j h n _ a b x, glue_push_right δ i j h n _ a b y⟩

end HodgeConjecture.ClopenBetti

end
