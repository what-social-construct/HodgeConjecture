module

public import HodgeConjecture.Geometry.QuadricVanishingSphere
public import HodgeConjecture.Realization.Betti.ProjectiveLineProductConjugateGraph
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# A neighborhood of the conjugation graph

In the real unit sphere coordinates, join the second point to the conjugate
of the first by a straight segment. Avoiding the origin along this segment
is an open condition by compactness of the parameter interval. Normalizing
the segment gives a homotopy from the neighborhood inclusion to a map
factoring through the graph, so restriction to this neighborhood kills
every degree-two class with zero graph test.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.QuadricGraphNeighborhood

open CategoryTheory ProjectiveLineComplexPoints ProjectiveLineProductComplexPoints
open ProjectiveLineProductBetti ProjectiveLineProductGraph ProjectiveLineBettiCohomology
open ProjectiveLineConjugation (pointMap)
open QuadricVanishingSphere SingularCochains SingularSubcomplexes

/-- The actual conjugation graph in the scheme product. -/
def A : Set ProductSpace := Set.range (graph pointMap)

/-- The two analytic coordinates of a point of the scheme product. -/
def coordinates : ProductSpace ≃ₜ Point × Point :=
  pointsHomeomorph.trans (canonicalHomeomorph.symm.prodCongr canonicalHomeomorph.symm)

theorem coordinates_graph (p : Point) :
    coordinates (graph pointMap p) = (p, pointMap p) :=
  coordinates.apply_symm_apply _

theorem closed_A : IsClosed A := by
  let : T2Space ProductSpace := coordinates.isEmbedding.t2Space
  exact (isCompact_range (graph pointMap).hom.continuous).isClosed

def lengthSq (v : Triple) : ℝ := v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2

theorem continuous_lengthSq : Continuous lengthSq := by
  unfold lengthSq
  fun_prop

theorem lengthSq_direction (p : Point) : lengthSq (direction p) = 1 := by
  simpa only [lengthSq, sphere, Set.mem_ofPred_eq, one_pow] using direction_mem p

def segment (x : unitInterval × ProductSpace) : Triple :=
  (1 - x.1.val) • direction (coordinates x.2).2 +
    x.1.val • direction (pointMap (coordinates x.2).1)

theorem continuous_segment : Continuous segment :=
  ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_direction.comp (coordinates.continuous.comp continuous_snd).snd)).add
  ((continuous_subtype_val.comp continuous_fst).smul (continuous_direction.comp
    (pointMap.hom.continuous.comp (coordinates.continuous.comp continuous_snd).fst)))

/-- Remove exactly the pairs where radial normalization fails at some time. -/
def U : Set ProductSpace :=
  (Prod.snd '' {x : unitInterval × ProductSpace | lengthSq (segment x) = 0})ᶜ

theorem open_U : IsOpen U :=
  (isClosedMap_snd_of_compactSpace _
    (isClosed_eq (continuous_lengthSq.comp continuous_segment)
      (continuous_const (y := (0 : ℝ))))).isOpen_compl

theorem A_subset_U : A ⊆ U := by
  rintro _ ⟨p, rfl⟩ ⟨⟨t, x⟩, ht, he⟩
  change x = graph pointMap p at he
  subst x
  change lengthSq (segment (t, graph pointMap p)) = 0 at ht
  dsimp only [segment] at ht
  rw [coordinates_graph p] at ht
  simp only [← add_smul, sub_add_cancel, one_smul, lengthSq_direction] at ht
  exact one_ne_zero ht

def chord (x : unitInterval × U) : Triple := segment (x.1, x.2.val)

theorem continuous_chord : Continuous chord :=
  continuous_segment.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem lengthSq_chord_pos (x : unitInterval × U) : 0 < lengthSq (chord x) := by
  have h : lengthSq (chord x) ≠ 0 := fun h ↦ x.2.prop ⟨(x.1, x.2.val), h, rfl⟩
  exact lt_of_le_of_ne
    (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) h.symm

/-- The second coordinate moves along a radially normalized straight segment. -/
def path (x : unitInterval × U) : sphere 1 :=
  ⟨(Real.sqrt (lengthSq (chord x)))⁻¹ • chord x, by
    have h := lengthSq_chord_pos x
    simp only [sphere, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow]
    rw [← mul_add, ← mul_add, inv_pow, Real.sq_sqrt h.le, one_pow]
    exact inv_mul_cancel₀ h.ne'⟩

theorem continuous_path : Continuous path :=
  (((Real.continuous_sqrt.comp (continuous_lengthSq.comp continuous_chord)).inv₀
    (fun x ↦ (Real.sqrt_pos.2 (lengthSq_chord_pos x)).ne')).smul continuous_chord).subtype_mk _

theorem path_zero (x : U) :
    path (0, x) = sphereHomeomorph 1 one_ne_zero (coordinates x.val).2 := by
  apply Subtype.ext
  simp [path, chord, segment, lengthSq_direction, vanishing]

theorem path_one (x : U) :
    path (1, x) = sphereHomeomorph 1 one_ne_zero (pointMap (coordinates x.val).1) := by
  apply Subtype.ext
  simp [path, chord, segment, lengthSq_direction, vanishing]

def first : TopCat.of U ⟶ Line :=
  TopCat.ofHom ⟨fun x ↦ (coordinates x.val).1,
    (coordinates.continuous.comp continuous_subtype_val).fst⟩

/-- Homotopy in the original scheme product, with the first point fixed. -/
def graphHomotopy : TopCat.Homotopy (subsetInclusion ProductSpace U) (first ≫ graph pointMap) where
  toFun x := coordinates.symm ((coordinates x.2.val).1,
    (sphereHomeomorph 1 one_ne_zero).symm (path x))
  continuous_toFun := coordinates.symm.continuous.comp
    ((coordinates.continuous.comp (continuous_subtype_val.comp continuous_snd)).fst.prodMk
      ((sphereHomeomorph 1 one_ne_zero).symm.continuous.comp continuous_path))
  map_zero_left x := by
    change coordinates.symm ((coordinates x.val).1,
      (sphereHomeomorph 1 one_ne_zero).symm (path (0, x))) = x.val
    rw [path_zero, Homeomorph.symm_apply_apply, Prod.mk.eta, Homeomorph.symm_apply_apply]
  map_one_left x := by
    change coordinates.symm ((coordinates x.val).1,
      (sphereHomeomorph 1 one_ne_zero).symm (path (1, x))) = _
    rw [path_one, Homeomorph.symm_apply_apply]
    rfl

theorem restriction_zero (z : ProductH2) (hz : test pointMap z = 0) :
    cohomologyPullback (subsetInclusion ProductSpace U) 2 z = 0 := by
  have hg : cohomologyPullback (graph pointMap) 2 z = 0 := by
    apply h2Equiv.injective
    rw [map_zero]
    exact hz
  rw [SingularHomotopy.cohomologyPullback_eq_of_homotopy graphHomotopy,
    cohomologyPullback_comp, ModuleCat.comp_apply, hg, map_zero]

theorem exists_neighborhood (z : ProductH2) (hz : test pointMap z = 0) :
    ∃ V : Set ProductSpace, IsOpen V ∧ A ⊆ V ∧
      cohomologyPullback (subsetInclusion ProductSpace V) 2 z = 0 :=
  ⟨U, open_U, A_subset_U, restriction_zero z hz⟩

end HodgeConjecture.QuadricGraphNeighborhood

end
