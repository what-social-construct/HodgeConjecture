module

public import HodgeConjecture.Cycles.FieldDimensionFunction
public import HodgeConjecture.Cycles.RationalChow
public import HodgeConjecture.Realization.DeRham.AnalyticBettiComparison
public import HodgeConjecture.Realization.DeRham.HypercohomologyFiltration
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The rational Hodge target for smooth projective complex varieties

Start with `GeometricHodge.Statement`. This is a proposition to prove for
the geometric cycle class maps. No projector, cover, group action, or
choice of period isomorphism enters the statement.

The scheme, Chow quotient, analytic Betti space, comparison map and
filtration are specified below. The remaining map argument must be
constructed and identified with the geometric cycle class map. The
classical interpretation also requires the comparison and Hodge
filtration theorems in this generality. Neither obligation follows
from the definition.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GeometricHodge

open AlgebraicGeometry CategoryTheory SchemeCycles
open scoped Manifold ContDiff

section Projectivity

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Projective N-space with its standard grading. -/
def projectiveSpace (N : ℕ) : Scheme.{0} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)

def projectiveSpaceMap (N : ℕ) : projectiveSpace N ⟶ Spec (.of ℂ) :=
  let G := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
  Proj.toSpecZero G ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ ↥(G 0)))

/-- Projectivity is witnessed by a closed immersion over the given base. -/
def Projective {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) : Prop :=
  ∃ (N : ℕ) (i : X ⟶ projectiveSpace N), IsClosedImmersion i ∧ i ≫ projectiveSpaceMap N = f

private theorem compact_projectiveSpace (N : ℕ) : CompactSpace (projectiveSpace N) := by
  let G := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
  let _ : IsScalarTower ℂ (G 0) (MvPolynomial (Fin (N + 1)) ℂ) :=
    IsScalarTower.of_algebraMap_eq (R := ℂ) (S := ↥(G 0))
      (A := MvPolynomial (Fin (N + 1)) ℂ) fun _ ↦ rfl
  let _ : Algebra.FiniteType (G 0) (MvPolynomial (Fin (N + 1)) ℂ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ _ _
  let _ : CompactSpace (Spec (.of ↥(G 0))) :=
    Scheme.compactSpace_of_isAffine (Spec (.of ↥(G 0)))
  exact QuasiCompact.compactSpace_of_compactSpace (Proj.toSpecZero G)

end Projectivity

/-- The index is fixed geometrically. The smooth relative dimension is
constant on the scheme. We impose no connectedness or irreducibility test. -/
structure Variety where
  scheme : Scheme.{0}
  map : scheme ⟶ Spec (.of ℂ)
  dim : ℕ
  smooth : SmoothOfRelativeDimension dim map
  projective : Projective map

attribute [instance] Variety.smooth

instance (V : Variety) : LocallyOfFiniteType V.map := by
  let _ : Smooth V.map := SmoothOfRelativeDimension.smooth (n := V.dim) (f := V.map)
  infer_instance

instance (V : Variety) : IsNoetherian V.scheme := by
  obtain ⟨N,i,hi,_⟩ := V.projective
  let _ := compact_projectiveSpace N
  let _ := QuasiCompact.compactSpace_of_compactSpace i
  exact { __ := LocallyOfFiniteType.isLocallyNoetherian V.map }

section Fixed

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) (d p : ℕ)

/-- Dimension grading is signed, so p > d never becomes dimension zero. -/
abbrev Chow [IsNoetherian X] [LocallyOfFiniteType f] :=
  RationalChowGroup (DimensionFunction.ofLocallyOfFiniteType ℂ X f) ((d : ℤ) - p)

/-- Rational singular cohomology of the scheme's canonical complex points. -/
abbrev Betti := SchemeBetti.Cohomology f (2 * p)

variable [SmoothOfRelativeDimension d f]

attribute [local instance] HasDerivedCategory.standard

/-- Pull back the image of the degree-truncated holomorphic complex
along the constructed complex-linear comparison. -/
def filtration (q : ℤ) : Submodule ℂ (RationalComplexification.Space (Betti f p)) :=
  (HypercohomologyFiltration.filtration
    (SheafHypercohomology.globalSections ℂ (SchemeBetti.space f))
    (HolomorphicAtlas.complex (Fin d → ℂ) (Scheme.ComplexPoints f)) ((2 * p : ℕ) : ℤ) q.toNat).comap
      (Scheme.ComplexPoints.holomorphicBettiComparison (x := f) d (2 * p))

/-- Membership is fixed before a cycle map is supplied. -/
def hodgeClasses : Submodule ℚ (Betti f p) :=
  HodgeFiltration.rationalHodgeClasses (filtration f d p) p

theorem mem_hodgeClasses_iff (α : Betti f p) :
    α ∈ hodgeClasses f d p ↔
      Scheme.ComplexPoints.holomorphicBettiComparison (x := f) d (2 * p)
        (RationalComplexification.embedding (Betti f p) α) ∈
      HypercohomologyFiltration.filtration
        (SheafHypercohomology.globalSections ℂ (SchemeBetti.space f))
        (HolomorphicAtlas.complex (Fin d → ℂ) (Scheme.ComplexPoints f)) ((2 * p : ℕ) : ℤ) p :=
  HodgeFiltration.mem_rationalHodgeClasses_iff (filtration f d p) p α

variable [IsNoetherian X] [LocallyOfFiniteType f]

/-- The fixed-(X,p) target. The implication runs from Hodge type to an
actual rational Chow witness. It does not need the converse inclusion. -/
def At (cl : Chow f d p →ₗ[ℚ] Betti f p) : Prop :=
  ∀ α : Betti f p, α ∈ hodgeClasses f d p → ∃ z : Chow f d p, cl z = α

end Fixed

/-- One proposed realization for every variety and codimension.
No type, generation, or vanishing property is built into this input. -/
abbrev CycleMaps :=
  ∀ (V : Variety) (p : ℕ), Chow V.map V.dim p →ₗ[ℚ] Betti V.map p

/-- Universal rational Hodge target, relative to the specified cycle maps.
The maps must be the geometric cycle class maps for the intended application. -/
def Statement (cl : CycleMaps) : Prop :=
  ∀ (V : Variety) (p : ℕ), At V.map V.dim p (cl V p)

end HodgeConjecture.GeometricHodge
