module

public import HodgeConjecture.Correspondence.GraphChow
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Closed graphs beyond deck transformations

A retraction need not be invertible. Its graph still defines an integral
cycle of the source degree on the relative pair scheme. Coefficients at
distinct graphs distinguish raw cycles. Separation of Chow classes
requires its own argument.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EndomorphismGraph

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeCycles SchemeCorrespondence

universe u

variable {X S : Scheme.{u}} (p : X ⟶ S) (g : X ⟶ X) (hg : g ≫ p = p)

def embedding : X ⟶ pullback p p :=
  pullback.lift (𝟙 X) g (by rw [Category.id_comp, hg])

theorem fst : embedding p g hg ≫ pullback.fst p p = 𝟙 X :=
  pullback.lift_fst _ _ _

theorem snd : embedding p g hg ≫ pullback.snd p p = g :=
  pullback.lift_snd _ _ _

variable [IsSeparated p]

instance closed : IsClosedImmersion (embedding p g hg) := by
  let : IsSeparated (pullback.fst p p) :=
    MorphismProperty.pullback_fst p p (inferInstance : IsSeparated p)
  let : IsClosedImmersion (embedding p g hg ≫ pullback.fst p p) := by
    rw [fst]
    infer_instance
  exact IsClosedImmersion.of_comp (embedding p g hg) (pullback.fst p p)

def sourceIso : X ≅ (embedding p g hg).ker.subscheme :=
  asIso (embedding p g hg).toImage

variable [IsIntegral X]

def support : IntegralClosedSubscheme (pullback p p) :=
  ⟨(embedding p g hg).ker, isIntegral_of_iso (sourceIso p g hg)⟩

theorem support_eq_iff (r : X ⟶ X) (hr : r ≫ p = p) :
    support p g hg = support p r hr ↔ g = r := by
  constructor
  · intro h
    have he : (embedding p g hg).ker ≤ (embedding p r hr).ker :=
      (congrArg Subtype.val h).le
    let l := IsClosedImmersion.lift (embedding p g hg) (embedding p r hr) he
    have hl : l ≫ embedding p g hg = embedding p r hr :=
      IsClosedImmersion.lift_fac _ _ he
    have hi : l = 𝟙 X := by
      rw [← Category.comp_id l, ← fst p g hg, ← Category.assoc, hl, fst, fst]
    rw [hi, Category.id_comp] at hl
    rw [← snd p g hg, hl, snd]
  · rintro rfl
    rfl

variable (k : Type u) [Field k] (b : S ⟶ Spec (.of k))
  [LocallyOfFiniteType (p ≫ b)] [LocallyOfFiniteType (graphPairStructure k p b)]

theorem degree :
    supportDegree (graphPairDimensionFunction k p b) (support p g hg) =
      graphChowDimension k p b := by
  have h := (supportDegree_ofLocallyOfFiniteType_eq_iff k (pullback p p)
    (graphPairStructure k p b) (support p g hg) (graphChowDimension k p b).toNat).mpr (by
      change topologicalKrullDim (embedding p g hg).ker.subscheme = _
      let e := Scheme.homeoOfIso (sourceIso p g hg)
      exact (IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph).symm.trans
        (topologicalKrullDim_eq_graphChowDimension k p b))
  simpa only [graphPairDimensionFunction, Int.toNat_of_nonneg (graphChowDimension_nonneg k p b)]
    using h

abbrev PairCycles :=
  cyclesOfDegree ℚ (graphPairDimensionFunction k p b) (graphChowDimension k p b)

def cycle : PairCycles p k b :=
  ⟨fundamentalCycle ℚ (support p g hg),
    fundamentalCycle_mem_cyclesOfDegree ℚ _ _ _ (degree p g hg k b)⟩

def coefficient : PairCycles p k b →ₗ[ℚ] ℚ where
  toFun z := z.val (support p g hg)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coefficient_self : coefficient p g hg k b (cycle p g hg k b) = 1 :=
  fundamentalCycle_apply_self ℚ _

theorem coefficient_other {r : X ⟶ X} (hr : r ≫ p = p) (hne : g ≠ r) :
    coefficient p g hg k b (cycle p r hr k b) = 0 :=
  Finsupp.single_eq_of_ne (mt (support_eq_iff p g hg r hr).mp hne)

theorem cycle_deck (σ : DeckTransformation p) :
    cycle p σ.toSchemeHom σ.toSchemeHom_comp k b = gradedGraphCycle k p b σ := rfl

variable [IsNoetherian (pullback p p)]

abbrev PairChow :=
  RationalChowGroup (graphPairDimensionFunction k p b) (graphChowDimension k p b)

def chow : PairChow p k b := rationalClassMap _ _ (cycle p g hg k b)

theorem chow_deck (σ : DeckTransformation p) :
    chow p σ.toSchemeHom σ.toSchemeHom_comp k b = graphChowClass k p b σ := rfl

section Coordinates

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

def pair (x y : V) : ℚ × ℚ →ₗ[ℚ] V :=
  LinearMap.coprod (LinearMap.toSpanSingleton ℚ _ x) (LinearMap.toSpanSingleton ℚ _ y)

theorem pair_apply (x y : V) (a b : ℚ) : pair x y (a,b) = a • x + b • y := rfl

/-- With independent desired images, existence of a linear evaluation
is exactly separation of the original generators. Only its restriction
to their span is prescribed. -/
theorem evaluation_iff (x y : V) (u v : W) (hu : Function.Injective (pair u v)) :
    (∃ E : V →ₗ[ℚ] W, E x = u ∧ E y = v) ↔ Function.Injective (pair x y) := by
  constructor
  · rintro ⟨E,ex,ey⟩ ⟨a,b⟩ ⟨c,d⟩ h
    apply hu
    simpa only [pair_apply, map_add, map_smul, ex, ey] using congrArg E h
  · intro h
    obtain ⟨D,hD⟩ := (pair x y).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
    refine ⟨(pair u v).comp D, ?_, ?_⟩
    · have he := LinearMap.congr_fun hD (1,0)
      simp only [LinearMap.comp_apply, pair_apply, one_smul, zero_smul, add_zero,
        LinearMap.id_apply] at he
      rw [LinearMap.comp_apply, he, pair_apply, one_smul, zero_smul, add_zero]
    · have he := LinearMap.congr_fun hD (0,1)
      simp only [LinearMap.comp_apply, pair_apply, one_smul, zero_smul, zero_add,
        LinearMap.id_apply] at he
      rw [LinearMap.comp_apply, he, pair_apply, one_smul, zero_smul, zero_add]

/-- On a two-graph span, separation in the quotient says precisely
that no nonzero combination of these cycles is a relation. -/
theorem quotient_iff (q : V →ₗ[ℚ] W) (x y : V) :
    Function.Injective (pair (q x) (q y)) ↔
      ∀ a b : ℚ, a • x + b • y ∈ LinearMap.ker q → a = 0 ∧ b = 0 := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h a b hab
    have e : (a,b) = (0 : ℚ × ℚ) := h (a,b) (by
      rw [pair_apply, ← map_smul, ← map_smul, ← map_add]
      exact hab)
    exact Prod.mk.inj e
  · rintro h ⟨a,b⟩ he
    have e := h a b (by rw [LinearMap.mem_ker, map_add, map_smul, map_smul]; exact he)
    exact Prod.ext e.1 e.2

end Coordinates

omit [AlgebraicGeometry.IsNoetherian (pullback p p)] in
theorem cycle_pair_injective {r : X ⟶ X} (hr : r ≫ p = p) (hne : g ≠ r) :
    Function.Injective (pair (cycle p g hg k b) (cycle p r hr k b)) := by
  rintro ⟨a,b'⟩ ⟨c,d⟩ h
  have hf := congrArg (coefficient p g hg k b) h
  have hs := congrArg (coefficient p r hr k b) h
  apply Prod.ext
  · simpa only [pair_apply, map_add, map_smul, coefficient_self,
      coefficient_other p g hg k b hr hne, smul_eq_mul, mul_one, mul_zero, add_zero] using hf
  · simpa only [pair_apply, map_add, map_smul, coefficient_self,
      coefficient_other p r hr k b hg hne.symm, smul_eq_mul, mul_one, mul_zero, zero_add] using hs

end HodgeConjecture.EndomorphismGraph
