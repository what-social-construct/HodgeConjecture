module

public import HodgeConjecture.Geometry.DiagonalOrbitBoundary
public import HodgeConjecture.Geometry.DiagonalTranslation
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Scheme-theoretic exclusion of simultaneous fixed maps

An affine endomorphism fixes a morphism from an arbitrary test scheme
exactly when the morphism factors through the quotient by the differences
of functions. On the torus a nonidentity translation has a unit among
these differences.

A map fixed under all pure relabelings in a transitive group factors
through the open torus. If a nonidentity translation also fixes it,
its source must therefore be empty. These are equalities of morphisms,
which are stronger than fixedness of underlying topological points.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.AffineFixedLocus

open AlgebraicGeometry CategoryTheory

universe u v

variable {A : Type u} [CommRing A] (σ : A →+* A)

/-- The ideal cutting out the equalizer of Spec σ and the identity. -/
def differenceIdeal : Ideal A := Ideal.span (Set.range (fun x ↦ σ x - x))

theorem differenceIdeal_le_ker_iff {B : Type v} [CommRing B] (φ : A →+* B) :
    differenceIdeal σ ≤ RingHom.ker φ ↔ ∀ x, φ (σ x) = φ x := by
  rw [differenceIdeal, Ideal.span_le, Set.range_subset_iff]
  change (∀ x, σ x - x ∈ RingHom.ker φ) ↔ _
  simp only [RingHom.mem_ker, map_sub, sub_eq_zero]

variable {Y : Scheme.{u}} (f : Y ⟶ Spec (.of A))

theorem fixed_iff_killed :
    f ≫ Spec.map (CommRingCat.ofHom σ) = f ↔
      differenceIdeal σ ≤ RingHom.ker ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom := by
  rw [differenceIdeal_le_ker_iff]
  have hc : (Scheme.ΓSpecIso (.of A)).inv ≫ (f ≫ Spec.map (CommRingCat.ofHom σ)).appTop =
      CommRingCat.ofHom σ ≫ (Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop := by
    rw [Scheme.Hom.comp_appTop, Scheme.ΓSpecIso_inv_naturality_assoc]
  constructor
  · intro hf x
    rw [hf] at hc
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hc.symm) x
  · intro hk
    apply ext_to_Spec
    change (Scheme.ΓSpecIso (.of A)).inv ≫ (f ≫ Spec.map (CommRingCat.ofHom σ)).appTop =
      (Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop
    rw [hc]
    apply CommRingCat.hom_ext
    exact RingHom.ext hk

/-- The closed subscheme of scheme-theoretic fixed points. -/
abbrev inclusion := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (differenceIdeal σ)))

instance inclusion_isClosedImmersion : IsClosedImmersion (inclusion σ) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

theorem inclusion_fixed :
    inclusion σ ≫ Spec.map (CommRingCat.ofHom σ) = inclusion σ := by
  rw [inclusion, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact (differenceIdeal_le_ker_iff σ (Ideal.Quotient.mk (differenceIdeal σ))).mp
    (by rw [Ideal.mk_ker])

/-- Universal property on test schemes, with no reducedness hypothesis. -/
theorem fixed_iff_factors_uniquely :
    f ≫ Spec.map (CommRingCat.ofHom σ) = f ↔
      ∃! g : Y ⟶ Spec (.of (A ⧸ differenceIdeal σ)), g ≫ inclusion σ = f := by
  constructor
  · intro hf
    have hk := (fixed_iff_killed σ f).mp hf
    refine ⟨f.liftQuotient _ hk, f.liftQuotient_comp _ hk, ?_⟩
    intro g hg
    rw [← cancel_mono (inclusion σ), hg]
    exact (f.liftQuotient_comp _ hk).symm
  · rintro ⟨g,rfl,_⟩
    rw [Category.assoc, inclusion_fixed]

open CategoryTheory.Limits

/-- The fixed subscheme as a fork in the category of schemes. -/
def fixedFork : Fork (Spec.map (CommRingCat.ofHom σ)) (𝟙 _) :=
  Fork.ofι (inclusion σ) (by rw [inclusion_fixed, Category.comp_id])

/-- The affine difference quotient is the categorical equalizer. -/
def fixedForkIsLimit : IsLimit (fixedFork σ) :=
  Fork.IsLimit.ofExistsUnique fun t ↦
    (fixed_iff_factors_uniquely σ t.ι).mp (t.condition.trans (Category.comp_id _))

theorem isEmpty_of_fixed (htop : differenceIdeal σ = ⊤)
    (hf : f ≫ Spec.map (CommRingCat.ofHom σ) = f) : IsEmpty Y := by
  have hk := (fixed_iff_killed σ f).mp hf
  rw [htop] at hk
  refine ⟨fun y ↦ ?_⟩
  let _ : Nonempty (⊤ : Y.Opens) := ⟨⟨y,trivial⟩⟩
  have h1 := RingHom.mem_ker.mp (hk (show (1 : A) ∈ (⊤ : Ideal A) from trivial))
  exact one_ne_zero ((map_one _).symm.trans h1)

end HodgeConjecture.AffineFixedLocus

namespace HodgeConjecture.MonomialAction

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra AffineFixedLocus

universe u

variable {L : Type u} [AddCommGroup L] {k : Type u} [Field k]
    (χ : Multiplicative L →* kˣ)

/-- The differences for translation by χ on the torus with character lattice L. -/
abbrev translationIdeal := differenceIdeal (scale χ).toRingHom

theorem translationIdeal_eq_top_iff : translationIdeal χ = ⊤ ↔ χ ≠ 1 := by
  constructor
  · rintro ht rfl
    have hk : translationIdeal (1 : Multiplicative L →* kˣ) ≤
        RingHom.ker (RingHom.id (AddMonoidAlgebra k L)) := by
      apply (differenceIdeal_le_ker_iff _ _).mpr
      intro x
      change scale (1 : Multiplicative L →* kˣ) x = x
      induction x using AddMonoidAlgebra.induction_linear with
      | zero => rw [map_zero]
      | add _ _ hx hy => rw [map_add, hx, hy]
      | single m r => rw [scale_single, MonoidHom.one_apply, Units.val_one, mul_one]
    rw [ht] at hk
    exact one_ne_zero (RingHom.mem_ker.mp (hk (show (1 : AddMonoidAlgebra k L) ∈
      (⊤ : Ideal (AddMonoidAlgebra k L)) from trivial)))
  · intro h
    obtain ⟨m,hm⟩ := DFunLike.ne_iff.mp h
    have hne : (χ m : k) - 1 ≠ 0 := sub_ne_zero.mpr fun h' ↦ hm (Units.ext h')
    have hmem : scale χ (single m.toAdd 1) - single m.toAdd 1 ∈ translationIdeal χ :=
      Ideal.subset_span (Set.mem_range_self _)
    rw [scale_single, one_mul, ← single_sub] at hmem
    change single m.toAdd ((χ m : k) - 1) ∈ translationIdeal χ at hmem
    apply (Ideal.eq_top_iff_one _).mpr
    have hu := Ideal.mul_mem_left _ (single (-m.toAdd) ((χ m : k) - 1)⁻¹) hmem
    rw [single_mul_single, neg_add_cancel, inv_mul_cancel₀ hne] at hu
    exact hu

theorem translation_fixed_isEmpty {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of (AddMonoidAlgebra k L))) (hχ : χ ≠ 1)
    (hf : f ≫ Spec.map (CommRingCat.ofHom (scale χ).toRingHom) = f) :
    IsEmpty Y :=
  isEmpty_of_fixed _ f ((translationIdeal_eq_top_iff χ).mpr hχ) hf

end HodgeConjecture.MonomialAction

namespace HodgeConjecture.DiagonalToric

open AlgebraicGeometry CategoryTheory ProjectiveToric DiagonalWeights

universe u v

variable (k : Type u) [Field k] {I : Type u} [DecidableEq I] [Fintype I]
    {G : Type v} [Group G] (ρ : G →* Equiv.Perm I)

/-- A nonidentity translation fixing a morphism forces its image to
lie outside the open torus. No relabeling action is needed here. -/
theorem not_mem_chart_of_translation_fixed (b : I)
    (χ : Multiplicative (Lattice I) →* kˣ) (hχ : χ ≠ 1)
    {Y : Scheme.{u}} (f : Y ⟶ variety k I)
    (hact : f ≫ MonomialAction.act (degree weight)
      (χ.comp (exponent I).toMultiplicative) = f) (y : Y) :
    f y ∉ Proj.basicOpen (grades k I) (entry k b b) := by
  intro hy
  let g := Y.fromSpecResidueField y ≫ f
  have hr : Set.range g ⊆ Set.range (torusInclusion k b) := by
    rintro _ ⟨z,rfl⟩
    change g z ∈ (torusInclusion k b).opensRange
    rw [torusInclusion_range]
    change f (Y.fromSpecResidueField y z) ∈ _
    rwa [Scheme.fromSpecResidueField_apply]
  let t := IsOpenImmersion.lift (torusInclusion k b) g hr
  have ht : t ≫ torusInclusion k b = g := IsOpenImmersion.lift_fac _ _ hr
  suffices IsEmpty (Spec (Y.residueField y)) from this.false (default : Spec (Y.residueField y))
  apply MonomialAction.translation_fixed_isEmpty χ t hχ
  apply (cancel_mono (torusInclusion k b)).mp
  rw [Category.assoc, ← torusInclusion_act, ← Category.assoc, ht]
  rw [show g = Y.fromSpecResidueField y ≫ f from rfl, Category.assoc, hact]

/-- A nonempty test scheme cannot map into the simultaneous fixed locus
of a transitive family of pure relabelings and a nonidentity translation. -/
theorem simultaneous_fixed_isEmpty (htrans : ∀ i j : I, ∃ g, ρ g i = j)
    (b : I) (χ : Multiplicative (Lattice I) →* kˣ) (hχ : χ ≠ 1)
    {Y : Scheme.{u}} (f : Y ⟶ variety k I)
    (hrel : ∀ g, f ≫ relabel k (ρ g) = f)
    (hact : f ≫ MonomialAction.act (degree weight)
      (χ.comp (exponent I).toMultiplicative) = f) :
    IsEmpty Y := by
  refine ⟨fun y ↦ not_mem_chart_of_translation_fixed k b χ hχ f hact y ?_⟩
  apply mem_chart_of_fixed k ρ htrans
  intro g
  change (f ≫ relabel k (ρ g)) y = f y
  rw [hrel g]

end HodgeConjecture.DiagonalToric

end
