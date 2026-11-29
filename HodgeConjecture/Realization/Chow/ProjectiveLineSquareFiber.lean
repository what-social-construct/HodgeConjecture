module

public import HodgeConjecture.Realization.Chow.ProjectiveLineSquare
public import HodgeConjecture.Geometry.ProjectiveLineAffineChart
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Original scheme fibres and weighted ordinary point pullback for squaring

The finite indexing set consists of actual scheme points in the actual fibre.
No native Betti fibre set or cohomological transfer defines it. The local
lengths at zero and infinity are the existing scheme-theoretic lengths two.
At a nonzero affine point, its distinct partner under negation and the actual
rank-two fibre degree force both positive local lengths to equal one.

The raw point-cycle pullback, its original source grading and its ordinary
Chow quotient are retained literally. Reindexing to complex-valued points is
left to a realization comparison, rather than imported into this Chow leaf.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.ProjectiveLineSquareFiberChow

open AlgebraicGeometry CategoryTheory TopologicalSpace SchemeCycles ProjectiveLineCycles
open ProjectiveLineSquare ProjectiveLineSquareChow ProjectiveLineAffineChart
open scoped BigOperators

abbrev scheme := projectiveLine ℂ
abbrev map := ProjectiveLineSquare.square ℂ
abbrev BaseCycle := cyclesOfDegree ℚ (dimensionFunction ℂ) 0
abbrev CoverCycle := cyclesOfDegree ℚ (sourceDimension ℂ) 0

/-- The finite set of all actual source scheme points over the actual target point. -/
def schemeFiber (y : scheme) : Finset scheme :=
  (Set.finite_coe_iff.mp (finiteFiber_finite map y)).toFinset

@[simp]
theorem mem_schemeFiber_iff (x y : scheme) : x ∈ schemeFiber y ↔ map x = y := by
  exact (Set.finite_coe_iff.mp (finiteFiber_finite map y)).mem_toFinset

abbrev Fiber (y : scheme) := ↥(schemeFiber y : Set scheme)

/-- Reindexing retains exactly the original actual scheme-point fibre. -/
def schemeFiberEquiv (y : scheme) : Fiber y ≃ {x : scheme // map.base x = y} where
  toFun x := ⟨x.val, (mem_schemeFiber_iff x.val y).mp x.property⟩
  invFun x := ⟨x.val, (mem_schemeFiber_iff x.val y).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem source_dimension_zero (y : scheme) (hy : y ≠ genericPoint scheme)
    (x : scheme) (hx : map x = y) : dimensionFunction ℂ x = 0 := by
  have h := DimensionFunction.ofLocallyOfFiniteType_apply_of_isFinite ℂ
    (baseStructure ℂ) map x
  change sourceDimension ℂ x = dimensionFunction ℂ (map x) at h
  rw [sourceDimension_eq] at h
  rw [h, hx]
  exact dimensionFunction_eq_zero_of_ne_genericPoint ℂ y hy

/-- Every actual source point over an original point-cycle target is closed. -/
theorem source_isClosed (y : scheme) (hy : y ≠ genericPoint scheme)
    (x : scheme) (hx : map x = y) : IsClosed ({x} : Set scheme) :=
  isClosed_of_dimension_zero ℂ x (source_dimension_zero y hy x hx)

theorem source_ne_genericPoint (y : scheme) (hy : y ≠ genericPoint scheme)
    (x : scheme) (hx : map x = y) : x ≠ genericPoint scheme := by
  intro h
  have hd := source_dimension_zero y hy x hx
  rw [h, dimensionFunction_genericPoint] at hd
  norm_num at hd

/-- Residue degrees are the actual algebraically closed residue-field extensions. -/
theorem residueDegree_eq_one (y : scheme) (hy : y ≠ genericPoint scheme)
    (x : scheme) (hx : map x = y) : residueFieldDegree map x = 1 :=
  ProjectiveLineSquareChow.residueFieldDegree_eq_one ℂ x (source_isClosed y hy x hx)

/-- Actual positive local scheme lengths exhaust the actual global rank two. -/
theorem fiberMultiplicitySum (y : scheme) (hy : y ≠ genericPoint scheme) :
    (∑ x ∈ schemeFiber y, finiteFiberMultiplicity map x) = 2 := by
  classical
  have hd := finiteFiberDegree_eq_sum map y
  rw [finiteFiberDegree_eq_finrank, square_finrank] at hd
  have hi : (∑ᶠ x : Fiber y, finiteFiberMultiplicity map x.val) =
      ∑ᶠ x : {x : scheme // map.base x = y},
        residueFieldDegree map x.val * finiteFiberMultiplicity map x.val := by
    apply finsum_eq_of_bijective (schemeFiberEquiv y) (schemeFiberEquiv y).bijective
    intro x
    change finiteFiberMultiplicity map x.val =
      residueFieldDegree map x.val * finiteFiberMultiplicity map x.val
    rw [residueDegree_eq_one y hy x.val ((mem_schemeFiber_iff x.val y).mp x.property), one_mul]
  rw [finsum_eq_sum_of_fintype] at hi
  have hs : (∑ x : Fiber y, finiteFiberMultiplicity map x.val) =
      ∑ x ∈ schemeFiber y, finiteFiberMultiplicity map x :=
    Finset.sum_finset_coe (fun x : scheme ↦ finiteFiberMultiplicity map x) (schemeFiber y)
  exact hs.symm.trans (hi.trans hd.symm)

/-- Distinct affine evaluation coordinates give distinct actual scheme points. -/
theorem center_injective : Function.Injective (center ℂ) := by
  intro a b h
  have ha : affineCenter ℂ a = affineCenter ℂ b :=
    (projectiveLineXChart ℂ).isOpenEmbedding.injective h
  have hp : Polynomial.X - Polynomial.C a ∈ (affineCenter ℂ a).asIdeal := by
    rw [affineCenter_asIdeal]
    exact Ideal.subset_span (by simp)
  rw [ha] at hp
  change Polynomial.eval b (Polynomial.X - Polynomial.C a) ∈ (⊥ : Ideal ℂ) at hp
  have hb : b - a = 0 := by simpa using hp
  exact (sub_eq_zero.mp hb).symm

/-- The equation is obtained from the actual scheme evaluation-section identity. -/
theorem square_center (a : ℂ) : map (center ℂ a) = center ℂ (a ^ 2) := by
  have h := congrArg (fun f : Spec (.of ℂ) ⟶ scheme => f (default : Spec (.of ℂ)))
    (ProjectiveLineSquare.finiteSection_square ℂ a)
  change map (center ℂ a) = center ℂ (a ^ 2) at h
  exact h

private theorem center_ne_neg_center (a : ℂ) (ha : a ≠ 0) :
    center ℂ a ≠ center ℂ (-a) := by
  intro h
  have he := center_injective h
  have ht : (2 : ℂ) * a = 0 := by
    calc
      (2 : ℂ) * a = a + a := two_mul a
      _ = a + (-a) := congrArg (fun t : ℂ ↦ a + t) he
      _ = 0 := add_neg_cancel a
  exact ha ((mul_eq_zero.mp ht).resolve_left (by norm_num))

/-- At a nonzero affine source point the actual local fibre length is one.
Its distinct negated partner and the rank-two sum leave no extra length. -/
theorem finiteFiberMultiplicity_center (a : ℂ) (ha : a ≠ 0) :
    finiteFiberMultiplicity map (center ℂ a) = 1 := by
  classical
  let y := center ℂ (a ^ 2)
  have hy : y ≠ genericPoint scheme := center_ne_genericPoint ℂ (a ^ 2)
  have haF : center ℂ a ∈ schemeFiber y :=
    (mem_schemeFiber_iff _ _).mpr (square_center a)
  have hnF : center ℂ (-a) ∈ schemeFiber y := by
    apply (mem_schemeFiber_iff _ _).mpr
    simpa only [neg_sq] using square_center (-a)
  have hne := center_ne_neg_center a ha
  have hsub : ({center ℂ a, center ℂ (-a)} : Finset scheme) ⊆ schemeFiber y := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact haF
    · exact hnF
  have hle : finiteFiberMultiplicity map (center ℂ a) +
      finiteFiberMultiplicity map (center ℂ (-a)) ≤ 2 := by
    calc
      _ = ∑ x ∈ ({center ℂ a, center ℂ (-a)} : Finset scheme),
          finiteFiberMultiplicity map x := (Finset.sum_pair hne).symm
      _ ≤ ∑ x ∈ schemeFiber y, finiteFiberMultiplicity map x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)
      _ = 2 := fiberMultiplicitySum y hy
  have hp := finiteFiberMultiplicity_pos map (center ℂ a)
  have hn := finiteFiberMultiplicity_pos map (center ℂ (-a))
  omega

theorem finiteFiberMultiplicity_zero : finiteFiberMultiplicity map (projectiveLineZero ℂ) = 2 :=
  ProjectiveLineSquareChow.zero_finiteFiberMultiplicity ℂ

theorem finiteFiberMultiplicity_infinity :
    finiteFiberMultiplicity map (projectiveLineInfinity ℂ) = 2 :=
  ProjectiveLineSquareChow.infinity_finiteFiberMultiplicity ℂ

/-- The original raw fibre cycle, indexed by every actual scheme preimage. -/
def fiberCycle (y : scheme) (hy : y ≠ genericPoint scheme) : BaseCycle :=
  ∑ x : Fiber y, (finiteFiberMultiplicity map x.val : ℚ) •
    pointCycle ℂ ℚ x.val
      (source_ne_genericPoint y hy x.val ((mem_schemeFiber_iff x.val y).mp x.property))

/-- The same raw representative in the actual composite structure-map grading. -/
def sourceFiberCycle (y : scheme) (hy : y ≠ genericPoint scheme) : CoverCycle :=
  coverCycle ℂ (fiberCycle y hy)

/-- The actual raw pullback retains all original point supports and local lengths. -/
theorem finiteFiberPullback_point (y : scheme) :
    finiteFiberPullback map ℚ (fundamentalCycle ℚ (pointSupport scheme y)) =
      ∑ x : Fiber y, (finiteFiberMultiplicity map x.val : ℚ) •
        fundamentalCycle ℚ (pointSupport scheme x.val) := by
  classical
  have hp (x : scheme) :
      finiteFiberPullback map ℚ (fundamentalCycle ℚ (pointSupport scheme y))
          (pointSupport scheme x) =
        (∑ q : Fiber y, (finiteFiberMultiplicity map q.val : ℚ) •
          fundamentalCycle ℚ (pointSupport scheme q.val)) (pointSupport scheme x) := by
    rw [finiteFiberPullback_apply_pointSupport, Finsupp.finsetSum_apply]
    by_cases hx : map x = y
    · let q : Fiber y := ⟨x, (mem_schemeFiber_iff x y).mpr hx⟩
      rw [hx, Finset.sum_eq_single q]
      · simp [q, fundamentalCycle]
      · intro r hr hrq
        have hrx : r.val ≠ x := fun h ↦ hrq (Subtype.ext h)
        have hs : pointSupport scheme r.val ≠ pointSupport scheme x :=
          fun h ↦ hrx ((pointEquivIntegralClosedSubscheme scheme).injective h)
        simp [fundamentalCycle, Ne.symm hs]
      · simp
    · have hs : pointSupport scheme (map x) ≠ pointSupport scheme y :=
        fun h ↦ hx ((pointEquivIntegralClosedSubscheme scheme).injective h)
      have hz : fundamentalCycle ℚ (pointSupport scheme y) (pointSupport scheme (map x)) = 0 := by
        simp [fundamentalCycle, hs]
      rw [hz, zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro q hq
      have hqx : q.val ≠ x := by
        intro h
        exact hx (h ▸ (mem_schemeFiber_iff q.val y).mp q.property)
      have hps : pointSupport scheme q.val ≠ pointSupport scheme x :=
        fun h ↦ hqx ((pointEquivIntegralClosedSubscheme scheme).injective h)
      simp [fundamentalCycle, Ne.symm hps]
  ext W
  simpa only [pointSupport_ambientGenericPoint] using hp (ambientGenericPoint W)

/-- Graded pullback retains the actual original source grading and raw representative. -/
theorem gradedFiniteFiberPullback_point (y : scheme) (hy : y ≠ genericPoint scheme) :
    gradedFiniteFiberPullback map ℂ ℚ (baseStructure ℂ) 0 (pointCycle ℂ ℚ y hy) =
      sourceFiberCycle y hy := by
  apply Subtype.ext
  simpa only [gradedFiniteFiberPullback_val, sourceFiberCycle, coverCycle, fiberCycle,
    Submodule.coe_sum, Submodule.coe_smul, pointCycle] using finiteFiberPullback_point y

/-- A point representative retains its original fundamental raw cycle. -/
theorem pointCycle_val (y : scheme) (hy : y ≠ genericPoint scheme) :
    (pointCycle ℂ ℚ y hy).val = fundamentalCycle ℚ (pointSupport scheme y) := rfl

theorem fiberCycle_val (y : scheme) (hy : y ≠ genericPoint scheme) :
    (fiberCycle y hy).val =
      ∑ x : Fiber y, (finiteFiberMultiplicity map x.val : ℚ) •
        fundamentalCycle ℚ (pointSupport scheme x.val) := by
  unfold fiberCycle
  rw [Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Submodule.coe_smul, pointCycle_val]

/-- The original raw identity is retained independently of grading conversion. -/
theorem finiteFiberPullback_pointCycle_val (y : scheme) (hy : y ≠ genericPoint scheme) :
    finiteFiberPullback map ℚ (pointCycle ℂ ℚ y hy).val = (fiberCycle y hy).val := by
  rw [pointCycle_val]
  exact (finiteFiberPullback_point y).trans (fiberCycle_val y hy).symm

/-- The original ordinary rational class of the same actual point-cycle representative. -/
def pointClass (y : scheme) (hy : y ≠ genericPoint scheme) : BaseChow ℂ :=
  rationalClassMap (dimensionFunction ℂ) 0 (pointCycle ℂ ℚ y hy)

theorem fiberCycle_classMap (y : scheme) (hy : y ≠ genericPoint scheme) :
    rationalClassMap (dimensionFunction ℂ) 0 (fiberCycle y hy) =
      ∑ x : Fiber y, (finiteFiberMultiplicity map x.val : ℚ) •
        pointClass x.val
          (source_ne_genericPoint y hy x.val ((mem_schemeFiber_iff x.val y).mp x.property)) := by
  change rationalClassMap (dimensionFunction ℂ) 0 (∑ x : Fiber y,
    (finiteFiberMultiplicity map x.val : ℚ) • pointCycle ℂ ℚ x.val
      (source_ne_genericPoint y hy x.val ((mem_schemeFiber_iff x.val y).mp x.property))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro x hx
  exact (rationalClassMap (dimensionFunction ℂ) 0).map_smul _ _

/-- The original flat Chow map is induced by exactly this actual weighted fibre cycle. -/
theorem actualPull_pointClass (y : scheme) (hy : y ≠ genericPoint scheme) :
    actualPull ℂ (pointClass y hy) =
      rationalClassMap (sourceDimension ℂ) 0 (sourceFiberCycle y hy) := by
  change rationalClassMap (sourceDimension ℂ) 0
    (gradedFiniteFiberPullback map ℂ ℚ (baseStructure ℂ) 0 (pointCycle ℂ ℚ y hy)) = _
  rw [gradedFiniteFiberPullback_point]

theorem chowEquiv_sourceFiberCycle (y : scheme) (hy : y ≠ genericPoint scheme) :
    chowEquiv ℂ (rationalClassMap (sourceDimension ℂ) 0 (sourceFiberCycle y hy)) =
      rationalClassMap (dimensionFunction ℂ) 0 (fiberCycle y hy) := by
  have hs : rationalClassMap (sourceDimension ℂ) 0 (sourceFiberCycle y hy) =
      (chowEquiv ℂ).symm (rationalClassMap (dimensionFunction ℂ) 0 (fiberCycle y hy)) :=
    (chowEquiv_symm_classMap ℂ (fiberCycle y hy)).symm
  exact (congrArg (chowEquiv ℂ) hs).trans ((chowEquiv ℂ).apply_symm_apply _)

/-- Only the proved structural grading comparison is transported; every summand is retained. -/
theorem chowEquiv_pull_pointClass (y : scheme) (hy : y ≠ genericPoint scheme) :
    chowEquiv ℂ (actualPull ℂ (pointClass y hy)) =
      ∑ x : Fiber y, (finiteFiberMultiplicity map x.val : ℚ) •
        pointClass x.val
          (source_ne_genericPoint y hy x.val ((mem_schemeFiber_iff x.val y).mp x.property)) := by
  exact ((congrArg (chowEquiv ℂ) (actualPull_pointClass y hy)).trans
    (chowEquiv_sourceFiberCycle y hy)).trans (fiberCycle_classMap y hy)

end HodgeConjecture.ProjectiveLineSquareFiberChow

end
