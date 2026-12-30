module

public import HodgeConjecture.Correspondence.FiniteProjectionDegree
public import HodgeConjecture.Correspondence.ProjectiveLineWeightedDegree
public import HodgeConjecture.Cycles.GenericFiberDimension
public import HodgeConjecture.Cycles.ProjectiveLineProductGenericDegree
public import HodgeConjecture.Cycles.ProductCurveProjection
public import HodgeConjecture.Cycles.ProperCurveFinite
public import HodgeConjecture.Geometry.ProductFiber
public import HodgeConjecture.Geometry.ProjectiveLineBaseChange
public import HodgeConjecture.Geometry.ProjectiveLineProper

/-!
# Generic curves of the first projection of a split quadric square

A horizontal relation carrier has dimension three. Its generic fiber
has dimension one, so a dominant projection to a ruling is finite.
The field norm and the weighted projective line formula then give
degree zero for every principal divisor.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricGenericFiber

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeCycles SchemeCorrespondence
open GenericFiberDegree GraphProjectionDegree

universe u

variable (k : Type u) [Field k]

local notation "X" => projectiveLineProduct k
local notation "f" => projectiveLineProductStructureMorphism k
local notation "π" => pullback.fst f f
local notation "δ" => graphPairDimensionFunction k f (𝟙 _)
local notation "n" => graphChowDimension k f (𝟙 _)
local notation "η" => genericPoint X

theorem product_degree : n = 2 := by
  unfold graphChowDimension
  simpa only [Category.comp_id, ProjectiveLineProductChow.dimensionFunction] using
    ProjectiveLineProductChow.generic_degree_two k

theorem product_dimension : topologicalKrullDim X = 2 := by
  rw [topologicalKrullDim_eq_graphChowDimension k f (𝟙 _), product_degree]
  norm_num

local instance pair_type : LocallyOfFiniteType (graphPairStructure k f (𝟙 _)) := by
  unfold graphPairStructure
  infer_instance

local instance pair_noetherian : IsNoetherian (pullback f f) where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian π
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace π

section Relation

variable (W : IntegralClosedSubscheme
  (pullback (projectiveLineProductStructureMorphism k) (projectiveLineProductStructureMorphism k)))

theorem carrier_dimension (hW : supportDegree δ W = n + 1) :
    topologicalKrullDim W.val.subscheme = 3 := by
  rw [product_degree] at hW
  have he := (supportDegree_ofLocallyOfFiniteType_eq_iff k _ (graphPairStructure k f (𝟙 _))
    W 3).mp (by norm_num; exact hW)
  norm_num at he
  exact he

theorem fiber_dimension (hW : supportDegree δ W = n + 1)
    [IsDominant (W.val.subschemeι ≫ π)] :
    topologicalKrullDim ((W.val.subschemeι ≫ π).fiber η) = 1 := by
  let := W.property
  have he := genericFiber_dimension k f (W.val.subschemeι ≫ π)
  rw [product_dimension, carrier_dimension k W hW, add_comm] at he
  apply (ENat.WithBot.add_one_cancel).mp
  apply (ENat.WithBot.add_one_cancel).mp
  rw [add_assoc, add_assoc]
  norm_num
  exact he

end Relation

/-- The norm transfers the weighted product formula along any dominant
map of a proper integral curve to the projective line. -/
theorem principal_of_projection {C : Scheme.{u}} [IsIntegral C] [IsNoetherian C]
    (g : C ⟶ projectiveLine k) [IsProper g] [IsDominant g]
    (hc : topologicalKrullDim C = 1) :
    PrincipalDegreeZero (g ≫ (projectiveLine k ↘ Spec (.of k))) := by
  have := isFinite_of_dominant_proper_curve g hc (topologicalKrullDim_projectiveLine k)
  exact principal_of_finite k _ g (projectiveLine_principal_degree k)

/-- Every integral curve in the split quadric satisfies the weighted
product formula, including over a non-algebraically closed field. -/
theorem principal_curve {C : Scheme.{u}} [IsIntegral C] [IsNoetherian C]
    (j : C ⟶ X) [IsClosedImmersion j] (hc : topologicalKrullDim C = 1) :
    PrincipalDegreeZero (j ≫ f) := by
  rcases dominant_projectiveLineProduct_projection k j hc with h | h
  · have he := principal_of_projection k (j ≫ projectiveLineProductFst k) hc
    rwa [Category.assoc, projectiveLineProductFst_comp_structureMorphism] at he
  · have he := principal_of_projection k (j ≫ projectiveLineProductSnd k) hc
    rwa [Category.assoc, projectiveLineProductSnd_comp_structureMorphism] at he

/-- Every fiber of a closed subscheme of the square is a closed subscheme
of the split quadric over the point's own residue field. -/
theorem fiber_embedding {T : Scheme.{u}} (j : T ⟶ pullback f f) [IsClosedImmersion j] (x : X) :
    ∃ i : (j ≫ π).fiber x ⟶ projectiveLineProduct ((X).residueField x), IsClosedImmersion i ∧
      i ≫ projectiveLineProductStructureMorphism ((X).residueField x) =
        (j ≫ π).fiberToSpecResidueField x := by
  let b := (X).fromSpecResidueField x ≫ f
  let φ := (Spec.preimage b).hom
  obtain ⟨m, hm⟩ := ProductFiber.square (ProjectiveLineBaseChange.square φ)
  have he : Spec.map (CommRingCat.ofHom φ) = b := Spec.map_preimage b
  rw [he] at hm
  exact ProductFiber.closed_fiber j x hm

/-- The first projection degree annihilates all degree-two principal
relations on the square of the split quadric over any field. -/
theorem killsPrincipal_fst : KillsPrincipal π δ n := by
  apply (killsPrincipal_iff_fiber π δ n).mpr
  intro W hW hd
  let := W.property
  obtain ⟨i, hi, he⟩ := fiber_embedding k W.val.subschemeι η
  have hz := principal_curve ((X).residueField η) i (fiber_dimension k W hW)
  rw [he] at hz
  exact hz

theorem killsPrincipal_snd : KillsPrincipal (pullback.snd f f) δ n :=
  GraphProjectionDegree.killsPrincipal_snd f k (𝟙 _) (killsPrincipal_fst k)

end HodgeConjecture.QuadricGenericFiber
