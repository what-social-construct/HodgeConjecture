module

public import HodgeConjecture.Realization.Chow.ToricVertexClasses
public import HodgeConjecture.Realization.Chow.ToricSignedExchange
public import HodgeConjecture.Realization.ToricFixedHodge
public import HodgeConjecture.Realization.ToricLineTest
public import HodgeConjecture.Realization.Betti.ProjectiveLineResidueSign
public import HodgeConjecture.Realization.Betti.Examples.ProjectiveLineCanonicalPoints
import Mathlib.Tactic.NormNum

/-!
# Factor exchange and the one remaining vertex test

Inversion on the projective parameter exchanges the two endpoints of
the vertex curve. A comparison factoring through vertex zero-cycles
on the selected probes kills every selected cubic. Testing a single
vertex then suffices whenever a quadratic is selected.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.DiagonalVertexCurve

open AlgebraicGeometry CategoryTheory DiagonalToric SingularCochains
open ToricSupportedComparison ProjectiveLineComplexPoints

variable {I : Type} [DecidableEq I] {i j : I} (hij : i ≠ j)

theorem intertwines :
    curve hij ≫ transpose ℂ = ProjectiveLineResidueSign.swap ≫ curve hij := by
  apply (projectiveLineOpenCover ℂ).hom_ext
  rintro ⟨a⟩
  cases a
  · change projectiveLineXChart ℂ ≫ curve hij ≫ _ =
      projectiveLineXChart ℂ ≫ ProjectiveLineResidueSign.swap ≫ _
    rw [x_curve_assoc, ProjectiveLineResidueSign.x_swap_assoc, y_curve]
  · change projectiveLineYChart ℂ ≫ curve hij ≫ _ =
      projectiveLineYChart ℂ ≫ ProjectiveLineResidueSign.swap ≫ _
    rw [y_curve_assoc, transpose_twice, Category.comp_id,
      ProjectiveLineResidueSign.y_swap_assoc, x_curve]

def analytic : ProjectiveLineReciprocal.space ⟶ SingularSupports.space (DiagonalToric.Point I) :=
  TopCat.ofHom ⟨Scheme.ComplexPoints.map (curve hij) (curve_over hij) ∘ canonicalHomeomorph,
    (Scheme.ComplexPoints.continuous_map (curve hij) (curve_over hij)).comp
      canonicalHomeomorph.continuous⟩

theorem analytic_swap :
    analytic hij ≫ swap I = ProjectiveLineReciprocal.reciprocalMap ≫ analytic hij := by
  ext p : 1
  apply Scheme.ComplexPoints.ext
  change (schemeMorphism p ≫ curve hij) ≫ transpose ℂ =
    schemeMorphism (ProjectiveLineReciprocal.reciprocalMap p) ≫ curve hij
  rw [ProjectiveLineResidueSign.reciprocal_is_swap, Category.assoc, Category.assoc, intertwines]
  rfl

theorem pullback_swap (u : Betti I 2) :
    cohomologyPullback (analytic hij) 2 (cohomologyPullback (swap I) 2 u) =
      cohomologyPullback (analytic hij) 2 u :=
  ToricLineTest.pullback_swap _ (analytic_swap hij) u

/-- An unconditional restriction on every negative class in the toric model. -/
theorem pullback_negative {u : Betti I 2} (hu : cohomologyPullback (swap I) 2 u = -u) :
    cohomologyPullback (analytic hij) 2 u = 0 := by
  have hh := pullback_swap hij u
  rw [hu, map_neg] at hh
  have he := congrArg ProjectiveLineBettiCohomology.h2Equiv hh
  rw [map_neg] at he
  apply ProjectiveLineBettiCohomology.h2Equiv.injective
  rw [map_zero]
  exact neg_eq_self.mp he

end HodgeConjecture.DiagonalVertexCurve

namespace HodgeConjecture.GeometricHodge

open AlgebraicGeometry CategoryTheory SchemeCycles ToricVertexClasses
open SplitChowCorrespondence SplitResidualProbes SplitResidualObstruction SplitChowTranspose

variable {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)} {d p : ℕ}
  [SmoothOfRelativeDimension d f] [IsNoetherian X] [LocallyOfFiniteType f]
  (cl : Chow f d p →ₗ[ℚ] Betti f p) (K : Type) [Field K] {I : Type}
  [Fintype I] [DecidableEq I] (L : EndAlgebra K I →ₗ[ℚ] Betti f p)
  (hs : Stable K (residual K I ⊓ (hodgeClasses f d p).comap L))

local notation "E" => hodgeClasses f d p
local notation "U" => residual K I ⊓ Submodule.comap L (hodgeClasses f d p)

omit [AlgebraicGeometry.IsNoetherian X] [LocallyOfFiniteType f] in
include hs in
/-- Reversal only has to be intertwined on the selected subspace to
obtain the intertwining law on every corrected residual class. -/
theorem corrected_reversal (T : Module.End ℚ (Betti f p))
    (hT : ∀ x ∈ U, L (reverseMap K x) = T (L x)) :
    ∃ r, RestrictedVariations.SectionOn (filtrationReading f d p) r ((residual K I).map L) ∧
      ∀ x ∈ residual K I,
        RestrictedVariations.correct (filtrationReading f d p) r (L (reverseMap K x)) =
          T (RestrictedVariations.correct (filtrationReading f d p) r (L x)) := by
  obtain ⟨r, hr, h⟩ := signed_correction_square K L hs
  refine ⟨r, hr, fun x hx ↦ ?_⟩
  rw [h _ (reverse_mem_residual K hx), h _ hx, action_signedCorrespondence,
    action_signedCorrespondence, signedProjection_reverseMap]
  apply hT
  exact ((range_signedProjection_iff K U inf_le_left).mpr hs).le
    (LinearMap.mem_range_self (signedProjection K U) x)

variable {B : Submodule ℚ (Betti f p)}
  (hb : B ≤ LinearMap.range cl) (ht : B ≤ hodgeClasses f d p)
  (hc : hodgeClasses f d p ≤ B ⊔ (residual K I).map L)

attribute [local instance] ToricSupportedComparison.toric_noetherian

include hs hb ht hc in
/-- This is a test for comparisons which factor through vertex classes.
The comparison law is imposed only on signed probes of Hodge type.
A single arbitrary reference vertex is enough. -/
theorem at_iff_vertex_transfer {a b : I} (hab : a ≠ b)
    (P : RationalChowGroup (ToricVertexClasses.grading I) 0 →ₗ[ℚ] Betti f p)
    (compare : ∀ x ∈ generators K I, L x ∈ E →
      L x - P (ToricVertexClasses.realize K x) ∈ LinearMap.range cl) :
    At f d p cl ↔
      ((∃ i j : I, i ≠ j ∧ L (quadratic K i j) ∈ E) →
        P (vertexClass hab) ∈ LinearMap.range cl) := by
  have hcomp (x : EndAlgebra K I) (hx : x ∈ generators K I) (he : L x ∈ E) :
      obstruction K cl L x = 0 ↔ P (ToricVertexClasses.realize K x) ∈ LinearMap.range cl := by
    rw [obstruction_eq_zero_iff]
    change L x ∈ LinearMap.range cl ↔ _
    have h := compare x hx he
    constructor
    · intro hL
      have hp := (LinearMap.range cl).sub_mem hL h
      rwa [sub_sub_cancel] at hp
    · intro hp
      have hL := (LinearMap.range cl).add_mem h hp
      rwa [sub_add_cancel] at hL
  rw [at_iff_signed_probes cl K L hs hb ht hc]
  constructor
  · rintro h ⟨i,j,hij,he⟩
    have hq : quadratic K i j ∈ generators K I := ⟨i,j,hij,.inl rfl⟩
    have hz := (hcomp _ hq he).mp (h _ hq he)
    rw [realize_quadratic hij K, vertexClass_eq hij hab, map_smul] at hz
    exact ((LinearMap.range cl).smul_mem_iff (by norm_num : (-2 : ℚ) ≠ 0)).mp hz
  · intro h x hx he
    apply (hcomp _ hx he).mpr
    obtain ⟨i,j,hij,rfl | rfl⟩ := hx
    · rw [realize_quadratic hij K, vertexClass_eq hij hab, map_smul]
      exact (LinearMap.range cl).smul_mem _ (h ⟨i,j,hij,he⟩)
    · rw [realize_cubic hij K, map_zero]
      exact (LinearMap.range cl).zero_mem

end HodgeConjecture.GeometricHodge
