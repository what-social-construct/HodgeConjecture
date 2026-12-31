module

public import HodgeConjecture.Realization.GeometricHodgeStatement
public import HodgeConjecture.Geometry.Holomorphic.Dimension

/-!
# Codimensions above the dimension of the variety

Alternating forms vanish in degrees above the complex dimension. The
filtered complex is then zero, so the rational comparison detects only
the zero Hodge class. Independently the dimension grading leaves no
cycles in these degrees. This computes both sides without a global
comparison isomorphism or a choice of representatives.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Manifold ContDiff

namespace HodgeConjecture

attribute [local instance] HasDerivedCategory.standard

namespace HolomorphicAtlas

variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Every coordinate section of a form of degree above the dimension
vanishes. The same holds after descent through the atlas. -/
theorem formsSheaf_isZero_of_finrank_lt (n : ℕ) (hn : Module.finrank ℂ E < n) :
    IsZero (formsSheaf E M n) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro η
  change (η : Forms E U.unop n) = 0
  apply Subtype.ext
  funext e
  exact HolomorphicForms.section_eq_zero_of_finrank_lt hn (η.val e)

/-- The whole filtered complex is zero, including its terms below the
cutoff. No acyclicity assumption on the individual sheaves is needed. -/
theorem filteredComplex_isZero_of_finrank_lt (p : ℕ) (hp : Module.finrank ℂ E < p) :
    IsZero (DegreeFiltration.complex (complex E M) p) := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex.hom_ext
  intro n
  rcases lt_or_ge n p with h | h
  · exact (DegreeFiltration.isZero_X_of_lt _ p n h).eq_of_src _ _
  · have hz : IsZero ((complex E M).X n) :=
      formsSheaf_isZero_of_finrank_lt E M n (hp.trans_le h)
    exact (hz.of_iso (DegreeFiltration.xIso _ p n h)).eq_of_src _ _

/-- The image filtration vanishes above the dimension in every
hypercohomological degree. -/
theorem filtration_eq_bot_of_finrank_lt (n : ℤ) (p : ℕ) (hp : Module.finrank ℂ E < p) :
    HypercohomologyFiltration.filtration
      (SheafHypercohomology.globalSections ℂ (TopCat.of M)) (complex E M) n p = ⊥ :=
  HypercohomologyFiltration.image_eq_bot_of_isZero _
    (DegreeFiltration.inclusion (complex E M) p)
    (filteredComplex_isZero_of_finrank_lt E M p hp) n

end HolomorphicAtlas

namespace GeometricHodge

open SchemeCycles

variable {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)} {d p : ℕ}

/-- There is no integral support of the negative dimension d − p. -/
theorem chow_subsingleton_of_dim_lt [IsNoetherian X] [LocallyOfFiniteType f]
    (hp : d < p) : Subsingleton (Chow f d p) := by
  let δ := DimensionFunction.ofLocallyOfFiniteType ℂ X f
  have hz (c : cyclesOfDegree ℚ δ ((d : ℤ) - p)) : c = 0 := by
    apply Subtype.ext
    ext W
    change c.val W = 0
    by_contra h
    have he := (mem_cyclesOfDegree_iff ℚ δ _ _).mp c.property W h
    have hn : 0 ≤ supportDegree δ W :=
      DimensionFunction.ofLocallyOfFiniteType_nonneg ℂ X f (ambientGenericPoint W)
    omega
  have : Subsingleton (cyclesOfDegree ℚ δ ((d : ℤ) - p)) :=
    ⟨fun x y ↦ (hz x).trans (hz y).symm⟩
  exact (rationalClassMap_surjective δ ((d : ℤ) - p)).subsingleton

theorem cycleMap_eq_zero_of_dim_lt [IsNoetherian X] [LocallyOfFiniteType f]
    (hp : d < p) (cl : Chow f d p →ₗ[ℚ] Betti f p) : cl = 0 := by
  have := chow_subsingleton_of_dim_lt (f := f) hp
  exact LinearMap.ext fun z ↦ (congrArg cl (Subsingleton.elim z 0)).trans (map_zero cl)

variable [SmoothOfRelativeDimension d f] [T2Space (Scheme.ComplexPoints f)]
    [SecondCountableTopology (Scheme.ComplexPoints f)]

/-- Only injectivity on rational classes is needed. Local compactness
comes from the constructed finite-dimensional charts. -/
theorem hodgeClasses_eq_bot_of_dim_lt (hp : d < p) : hodgeClasses f d p = ⊥ := by
  have : LocallyCompactSpace (Scheme.ComplexPoints f) :=
    ChartedSpace.locallyCompactSpace (Fin d → ℂ) _
  apply bot_unique
  intro α hα
  rw [mem_hodgeClasses_iff] at hα
  have hf := HolomorphicAtlas.filtration_eq_bot_of_finrank_lt
    (Fin d → ℂ) (Scheme.ComplexPoints f) ((2 * p : ℕ) : ℤ) p (by simpa using hp)
  rw [hf, Submodule.mem_bot] at hα
  exact (Scheme.ComplexPoints.holomorphicBettiComparison_embedding_eq_zero_iff
    (x := f) d (2 * p) α).mp hα

variable [IsNoetherian X] [LocallyOfFiniteType f]

/-- The target is automatic for every proposed cycle map above the
dimension. The representative is the zero rational cycle. -/
theorem at_of_dim_lt (hp : d < p) (cl : Chow f d p →ₗ[ℚ] Betti f p) : At f d p cl := by
  intro α hα
  rw [hodgeClasses_eq_bot_of_dim_lt hp, Submodule.mem_bot] at hα
  exact ⟨0, (map_zero cl).trans hα.symm⟩

end GeometricHodge

end HodgeConjecture
