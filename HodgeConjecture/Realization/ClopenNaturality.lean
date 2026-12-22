module

public import HodgeConjecture.Realization.ClopenCycleClass
public import HodgeConjecture.Realization.OpenCycleClass

@[expose] public section

/-!
# Naturality of independently given cycle classes on complementary clopens

For a single pair, support on the opposite component is exactly the missing
cross term in each restriction square. For a map respecting every integral
support, the open descent theorem supplies both maps without further inputs.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.ClopenBetti

open AlgebraicGeometry CategoryTheory SchemeCycles ClopenChow

variable {U V Y : Scheme.{0}} [IsNoetherian Y]
  (p : Y ⟶ Spec (.of ℂ)) (δ : DimensionFunction Y)
  (i : U ⟶ Y) (j : V ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
  (h : Set.range i.base = (Set.range j.base)ᶜ) (n : ℤ) (m : ℕ)
  (L : RationalChowGroup δ n →ₗ[ℚ] SchemeBetti.Cohomology p m)
  (a : Component δ i n →ₗ[ℚ] SchemeBetti.Cohomology (i ≫ p) m)
  (b : Component δ j n →ₗ[ℚ] SchemeBetti.Cohomology (j ≫ p) m)

include h in
/-- A single restriction square is equivalent to same-component agreement
and existence of actual relative lifts on the opposite component.
Interchange the inclusions to test the other square. -/
theorem natural_iff_complement_supported [IsClosedImmersion i] [IsClosedImmersion j] :
    (∀ z, SchemeBetti.pullback (y := p) i rfl m (L z) =
      a (rationalChowOpenRestriction δ i n z)) ↔
    (∀ x, SchemeBetti.pullback (y := p) i rfl m (L (rationalChowPush δ i n x)) = a x) ∧
    (∀ y, ∃ τ : SingularSupports.Supported _ (Set.range (Scheme.ComplexPoints.map (y' := p) j rfl)) m,
      SingularSupports.forget _ _ m τ = L (rationalChowPush δ j n y)) := by
  have hs (y : Component δ j n) := SingularSupports.exists_forget_iff_pullback_eq_zero
    (SchemeBetti.map (y := p) i rfl)
    (Scheme.ComplexPoints.isOpenEmbedding_map_of_isOpenImmersion i rfl)
    (Set.range (Scheme.ComplexPoints.map (y' := p) j rfl))
    (range_complexPoints p i j h) m (L (rationalChowPush δ j n y))
  constructor
  · intro ha
    constructor
    · intro x
      rw [ha, rationalChowRestriction_push_self]
    · intro y
      apply (hs y).mpr
      change SchemeBetti.pullback (y := p) i rfl m (L (rationalChowPush δ j n y)) = 0
      have hy : rationalChowOpenRestriction δ i n (rationalChowPush δ j n y) = 0 :=
        LinearMap.congr_fun (rationalChowRestriction_push_cross δ i j h n).1 y
      rw [ha, hy, map_zero]
  · rintro ⟨ha, hb⟩ z
    have hz := map_reconstruct δ i j h n ((SchemeBetti.pullback (y := p) i rfl m).hom.comp L) z
    have hzero : SchemeBetti.pullback (y := p) i rfl m
        (L (rationalChowProjector δ j n z)) = 0 :=
      (hs _).mp (hb (rationalChowOpenRestriction δ j n z))
    exact hz.symm.trans ((congrArg₂ (· + ·) (ha (rationalChowOpenRestriction δ i n z))
      hzero).trans (add_zero _))

/-- An independent ambient map equals the native gluing precisely when both
original pullback squares commute. -/
theorem eq_cycleClass_iff :
    L = cycleClass p δ i j h n m a b ↔
      (∀ z, SchemeBetti.pullback (y := p) i rfl m (L z) =
        a (rationalChowOpenRestriction δ i n z)) ∧
      (∀ z, SchemeBetti.pullback (y := p) j rfl m (L z) =
        b (rationalChowOpenRestriction δ j n z)) := by
  constructor
  · rintro rfl
    exact ⟨fun z ↦ (cycleClass_restrict p δ i j h n m a b z).1,
      fun z ↦ (cycleClass_restrict p δ i j h n m a b z).2⟩
  · exact fun hh ↦ cycleClass_unique p δ i j h n m a b L hh.1 hh.2

/-- For a supported ambient map the induced component maps recover it
exactly, for arbitrary components and also when one of them is empty. -/
theorem eq_cycleClass_restrict (hL : OpenCycleClass.RespectsSupports p δ n m L) :
    L = cycleClass p δ i j h n m (OpenCycleClass.restrict p δ n m L i hL)
      (OpenCycleClass.restrict p δ n m L j hL) :=
  cycleClass_unique p δ i j h n m _ _ L
    (fun z ↦ (OpenCycleClass.restrict_apply p δ n m L i hL z).symm)
    (fun z ↦ (OpenCycleClass.restrict_apply p δ n m L j hL z).symm)

/-- On a clopen the induced map is computed by closed pushforward followed
by realization and pullback. This needs no choice of complementary scheme. -/
theorem restrict_eq_pullback_push [IsClosedImmersion i]
    (hL : OpenCycleClass.RespectsSupports p δ n m L) (x : Component δ i n) :
    OpenCycleClass.restrict p δ n m L i hL x =
      SchemeBetti.pullback (y := p) i rfl m (L (rationalChowPush δ i n x)) := by
  rw [← OpenCycleClass.restrict_apply p δ n m L i hL, rationalChowRestriction_push_self]

end HodgeConjecture.ClopenBetti

end
