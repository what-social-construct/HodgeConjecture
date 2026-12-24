module

public import HodgeConjecture.Realization.GeometricHodgeStatement
public import HodgeConjecture.Realization.FilteredHodgeTarget
public import HodgeConjecture.Realization.Chow.GraphDiagonalComparison
public import HodgeConjecture.Realization.Chow.ToricTransposeExclusion

/-!
# From the geometric Hodge target to exclusion

Only the adapter to the older model needs the type theorem for the cycle map.
The quotient and mixed-block tests are exact reformulations. The finite split
construction is a separate sufficient criterion with an explicit coverage input.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GeometricHodge

open AlgebraicGeometry CategoryTheory SchemeCycles ClassGraphProjector
open SplitChowCorrespondence SplitResidualProbes SplitResidualObstruction

section Fixed

variable {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)} {d p : ℕ}
  [SmoothOfRelativeDimension d f] [IsNoetherian X] [LocallyOfFiniteType f]
  (cl : Chow f d p →ₗ[ℚ] Betti f p)

abbrev model (hType : LinearMap.range cl ≤ hodgeClasses f d p) :
    RationalHodgeCycleClassModel (Chow f d p) (Betti f p) :=
  HodgeFiltration.cycleClassModel (filtration f d p) p cl hType

theorem at_iff_model (hType : LinearMap.range cl ≤ hodgeClasses f d p) :
    At f d p cl ↔ RationalHodgeConjectureAt (model cl hType) := Iff.rfl

/-- A Chow witness can be replaced by a rational cycle of the specified dimension. -/
theorem at_iff_cycle :
    At f d p cl ↔ ∀ α ∈ hodgeClasses f d p,
      ∃ c, cl (rationalClassMap (DimensionFunction.ofLocallyOfFiniteType ℂ X f)
        ((d : ℤ) - p) c) = α := by
  constructor
  · intro h α hα
    obtain ⟨z,hz⟩ := h α hα
    obtain ⟨c,hc⟩ := rationalClassMap_surjective _ _ z
    exact ⟨c,(congrArg cl hc).trans hz⟩
  · intro h α hα
    obtain ⟨c,hc⟩ := h α hα
    exact ⟨_,hc⟩

/-- Only nonzero images of Hodge classes modulo algebraic classes are
counterexamples. In particular a nonzero algebraic class never qualifies. -/
def Counterexample (α : Betti f p) : Prop :=
  α ∈ hodgeClasses f d p ∧ (LinearMap.range cl).mkQ α ≠ 0

theorem at_iff_no_counterexample :
    At f d p cl ↔ ¬ ∃ α, Counterexample cl α := by
  constructor
  · rintro h ⟨α,hα,hne⟩
    exact hne ((Submodule.Quotient.mk_eq_zero _).mpr (h α hα))
  · intro h α hα
    change α ∈ LinearMap.range cl
    apply (Submodule.Quotient.mk_eq_zero _).mp
    exact Classical.byContradiction (fun hne ↦ h ⟨α,hα,hne⟩)

theorem at_iff_mixed_zero :
    At f d p cl ↔ ∀ α ∈ hodgeClasses f d p,
      ∃ z : Chow f d p, (1 - operator α).comp ((comparison cl).comp (operator z)) = 0 := by
  simp only [At, complement_from_graph_zero_iff]

variable (K : Type) [Field K] {I : Type} [Fintype I] [DecidableEq I]
  (L : EndAlgebra K I →ₗ[ℚ] Betti f p)

/-- Coverage localizes any failure to at least one ordered off-diagonal
edge. This is a detection result, not an identification of that edge with α. -/
theorem counterexample_forces_edge (hc : Covers K cl L (hodgeClasses f d p))
    {α : Betti f p} (h : Counterexample cl α) :
    ∃ i j : I, i ≠ j ∧ obstruction K cl L (edge K i j) ≠ 0 :=
  exists_nonzero_edge K cl L _ hc h.1 h.2

theorem at_of_offDiagonal_vanishing (hc : Covers K cl L (hodgeClasses f d p))
    (hv : Vanishes K cl L) : At f d p cl :=
  fun _ h ↦ le_range_of_vanishing K cl L _ hc hv h

open ToricResidualExclusion DiagonalToric

variable {Y : Scheme.{0}} (S : ToricResidualExclusion.Support K cl L Y)

/-- Under coverage and an equivariant assignment a hypothetical failure
has a surviving ordered edge whose assigned morphism misses the torus
at every point, including when the test scheme is nonreduced. -/
theorem counterexample_on_boundary (hc : Covers K cl L (hodgeClasses f d p))
    {α : Betti f p} (h : Counterexample cl α) :
    ∃ i j : I, i ≠ j ∧ ∃ ha : obstruction K cl L (edge K i j) ≠ 0,
      ∀ y : Y, S.point _ ha y ∉ Proj.basicOpen (grades ℚ I) (entry ℚ i i) := by
  obtain ⟨i,j,hij,ha⟩ := counterexample_forces_edge cl K L hc h
  exact ⟨i,j,hij,ha,edge_on_boundary K cl L S hij ha⟩

/-- A local sufficient condition. Both coordinates must be present at
the same point. Nothing is required of the image of a zero obstruction. -/
theorem at_of_opposite_support (hc : Covers K cl L (hodgeClasses f d p))
    (h : ∀ i j : I, i ≠ j → ∀ ha : obstruction K cl L (edge K i j) ≠ 0,
      ∃ y : Y, supported ℚ (S.point _ ha y) i j ∧ supported ℚ (S.point _ ha y) j i) :
    At f d p cl := by
  apply (at_iff_no_counterexample cl).mpr
  rintro ⟨α,hα⟩
  obtain ⟨i,j,hij,ha,hb⟩ := counterexample_on_boundary cl K L S hc hα
  obtain ⟨y,hij',hji'⟩ := h i j hij ha
  exact no_composable_pair ℚ (hb y) hij' hji'

/-- A single intersection for each pair of surviving reversed residuals
suffices. The loci themselves need not be equal. -/
theorem at_of_transpose_intersection [IrreducibleSpace Y]
    (hc : Covers K cl L (hodgeClasses f d p)) (ht : MeetsTranspose K cl L S) :
    At f d p cl :=
  at_of_offDiagonal_vanishing cl K L hc (vanishes_of_transpose K cl L S ht)

/-- Given coverage and a flip-equivariant family, any nonalgebraic Hodge
class would force a residual and its reversal to survive with disjoint
closed images after toric transposition of the first. -/
theorem counterexample_forces_separation [IrreducibleSpace Y]
    (hc : Covers K cl L (hodgeClasses f d p)) {α : Betti f p} (h : Counterexample cl α) :
    ∃ x ∈ residual K I, ∃ (ha : obstruction K cl L x ≠ 0)
      (hb : obstruction K cl L (SplitChowTranspose.reverseMap K x) ≠ 0),
      Disjoint (locus K cl L S hb) (DiagonalToric.transpose ℚ '' locus K cl L S ha) := by
  by_contra hn
  have ht : MeetsTranspose K cl L S :=
    fun x hx ha hb hd ↦ hn ⟨x,hx,ha,hb,hd⟩
  exact (at_iff_no_counterexample cl).mp (at_of_transpose_intersection cl K L S hc ht) ⟨α,h⟩

end Fixed

variable (cl : CycleMaps)

theorem statement_iff_forFamily
    (hType : ∀ V p, LinearMap.range (cl V p) ≤ hodgeClasses V.map V.dim p) :
    Statement cl ↔ RationalHodgeConjectureForFamily (Variety := Variety)
      (ChowByVarietyCodim := fun V p ↦ Chow V.map V.dim p)
      (CohomologyByVarietyDegree := fun V n ↦ SchemeBetti.Cohomology V.map n)
      (fun V p ↦ model (cl V p) (hType V p)) := Iff.rfl

theorem statement_iff_no_counterexample :
    Statement cl ↔ ¬ ∃ V p α, Counterexample (cl V p) α := by
  simp only [Statement, at_iff_no_counterexample, not_exists]

theorem statement_iff_mixed_zero :
    Statement cl ↔ ∀ (V : Variety) (p : ℕ) (α : Betti V.map p),
      α ∈ hodgeClasses V.map V.dim p →
        ∃ z : Chow V.map V.dim p,
          (1 - operator α).comp ((comparison (cl V p)).comp (operator z)) = 0 := by
  simp only [Statement, at_iff_mixed_zero]

end HodgeConjecture.GeometricHodge
