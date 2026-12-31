module

public import HodgeConjecture.Realization.DeRham.HypercohomologyFiltration

/-!
# The upper bound of the image filtration

The truncated complex starts in degree p. Replacing it by an injective
complex with the same lower bound shows that its image in degree n < p vanishes.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.HypercohomologyFiltration

open CategoryTheory CategoryTheory.Limits

universe w

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] [EnoughInjectives C]
  {R : Type w} [Ring R] [HasDerivedCategory (ModuleCat.{w} R)]
  (G : C ⥤ ModuleCat.{w} R) [G.Additive]

/-- Derived cohomology of a truncated complex vanishes below its first term. -/
theorem isZero_filtered_of_lt (K : CochainComplex C ℕ) (p : ℕ) (n : ℤ)
    (hn : n < p) : IsZero ((functor G n).obj (DegreeFiltration.complex K p)) := by
  let U := DegreeFiltration.complex K p
  let A := BoundedBelowDerived.nonnegativePlus U
  let e := ComplexShape.embeddingUpIntGE 0
  have : A.obj.IsStrictlyGE (p : ℤ) := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    change IsZero ((U.extend e).X i)
    by_cases h : i < 0
    · exact U.isZero_extend_X e i (fun a ↦ by simp [e]; omega)
    · have he : e.f i.toNat = i := by simp [e, Int.toNat_of_nonneg (by omega : 0 ≤ i)]
      exact (DegreeFiltration.isZero_X_of_lt K p i.toNat (by omega)).of_iso (U.extendXIso e he)
  obtain ⟨L, hL, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective A (p : ℤ)
  let B := (InjectiveObject.ι C).mapCochainComplexPlus.obj L
  have : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C) i hi
  let iso := G.rightDerivedFunctorPlus.mapIso (asIso (DerivedCategory.Plus.Q.map i)) ≪≫
    (asIso (G.rightDerivedFunctorPlusUnit.app B)).symm
  let t := (DerivedCategory.Plus.homologyFunctor (ModuleCat.{w} R) n).mapIso iso ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{w} R) n).app
      (G.mapCochainComplexPlus.obj B).obj
  apply IsZero.of_iso _ t
  have hB : IsZero ((G.mapCochainComplexPlus.obj B).obj.X n) :=
    G.map_isZero ((InjectiveObject.ι C).map_isZero (L.obj.isZero_of_isStrictlyGE p n hn))
  exact ShortComplex.isZero_homology_of_isZero_X₂ _ hB

/-- The image filtration is zero above the cohomological degree. -/
theorem filtration_eq_bot_of_lt (K : CochainComplex C ℕ) (n : ℤ) (p : ℕ)
    (hn : n < p) : filtration G K n p = ⊥ := by
  have h := isZero_filtered_of_lt G K p n hn
  unfold filtration image
  rw [h.eq_of_src ((functor G n).map (DegreeFiltration.inclusion K p)) 0]
  exact LinearMap.range_zero

end HodgeConjecture.HypercohomologyFiltration
