module

public import HodgeConjecture.Cycles.FinitePushforwardCoefficients
public import HodgeConjecture.Cycles.FinitePushforwardComposition
public import HodgeConjecture.Cycles.RationalFiniteChowPushforward
public import HodgeConjecture.Realization.Chow.ProjectiveLineSquare
public import HodgeConjecture.Realization.Betti.ProjectiveLineResidueRepresentatives

/-!
# Reduced point classes on the image of a finite rational curve

For a finite morphism from the glued complex projective line, each
closed source point maps with residue degree one. The existing Chow
pushforward therefore equates the reduced classes of any two image
points. In particular this applies to the two chart origins.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ProjectiveLinePointTransport

open AlgebraicGeometry CategoryTheory SchemeCycles ProjectiveLineCycles

variable {Y : Scheme.{0}}

/-- The coefficient-one cycle of the reduced point closure in degree zero. -/
def reducedPointClass [IsNoetherian Y] (δ : DimensionFunction Y) (y : Y) (hy : δ y = 0) :
    RationalChowGroup δ 0 :=
  rationalClassMap δ 0 ⟨fundamentalCycle ℚ (pointSupport Y y),
    fundamentalCycle_mem_cyclesOfDegree ℚ δ 0 _ (by
      rw [supportDegree, ambientGenericPoint_pointSupport, hy])⟩

private theorem source_class_eq (δ : DimensionFunction (projectiveLine ℂ))
    (hδ : δ = dimensionFunction ℂ) (x y : projectiveLine ℂ) (hx : δ x = 0) (hy : δ y = 0) :
    reducedPointClass δ x hx = reducedPointClass δ y hy := by
  subst δ
  have h (z : projectiveLine ℂ) (hz : dimensionFunction ℂ z = 0) :
      reducedPointClass (dimensionFunction ℂ) z hz =
        ProjectiveLineBettiCycleClass.rationalInfinityClass := by
    have hne : z ≠ genericPoint (projectiveLine ℂ) := by
      rintro rfl
      rw [dimensionFunction_genericPoint] at hz
      exact one_ne_zero hz
    change rationalClassMap _ 0 (pointCycle ℂ ℚ z hne) = _
    rw [ProjectiveLineProjectedResidue.eq_degree_smul_infinity
        (rationalClassMap _ 0 (pointCycle ℂ ℚ z hne)),
      rationalChowDegree_pointCycle, one_smul]
  exact (h x hx).trans (h y hy).symm

variable (p : Y ⟶ Spec (.of ℂ)) (f : projectiveLine ℂ ⟶ Y)
    (hf : f ≫ p = (projectiveLine ℂ ↘ Spec (.of ℂ)))

include hf in
/-- A closed point is a section over ℂ. Its composite to the base has
degree one, so the intervening residue extension also has degree one. -/
theorem residueDegree_one (x : projectiveLine ℂ) (hx : x ≠ genericPoint (projectiveLine ℂ)) :
    residueFieldDegree f x = 1 := by
  have hc := ProjectiveLineSquareChow.isClosed_of_dimension_zero ℂ x
    (dimensionFunction_eq_zero_of_ne_genericPoint ℂ x hx)
  let s := pointOfClosedPoint (projectiveLine ℂ ↘ Spec (.of ℂ)) x hc
  have hs : s ≫ f ≫ p = 𝟙 _ := by rw [hf, pointOfClosedPoint_comp]
  have h : residueFieldDegree (s ≫ f ≫ p) default = 1 := by
    rw [hs]
    exact residueFieldMap_finrank_of_isIso _ _
  rw [residueFieldDegree_comp, residueFieldDegree_comp f p,
    show s.base default = x from pointOfClosedPoint_apply _ _ _ _] at h
  apply Nat.eq_one_of_dvd_one
  rw [← h]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

variable [LocallyOfFiniteType p] [IsFinite f]

private theorem dimension_congr (a b : projectiveLine ℂ ⟶ Spec (.of ℂ))
    [LocallyOfFiniteType a] [LocallyOfFiniteType b] (h : a = b) :
    DimensionFunction.ofLocallyOfFiniteType ℂ _ a = DimensionFunction.ofLocallyOfFiniteType ℂ _ b := by
  cases h
  rfl

include hf in
theorem image_dimension_zero (x : projectiveLine ℂ) (hx : x ≠ genericPoint (projectiveLine ℂ)) :
    DimensionFunction.ofLocallyOfFiniteType ℂ Y p (f x) = 0 := by
  rw [← DimensionFunction.ofLocallyOfFiniteType_apply_of_isFinite ℂ p f x,
    dimension_congr _ _ hf]
  exact dimensionFunction_eq_zero_of_ne_genericPoint ℂ x hx

variable [IsNoetherian Y]

include hf in
/-- Pushforward sends a reduced point to the reduced image without a
residue-degree factor, even at a ramification point. -/
theorem pushforward_point (x : projectiveLine ℂ) (hx : x ≠ genericPoint (projectiveLine ℂ)) :
    rationalChowFinitePushforward ℂ p f 0
      (reducedPointClass (DimensionFunction.ofLocallyOfFiniteType ℂ _ (f ≫ p)) x
        (by rw [dimension_congr _ _ hf]; exact dimensionFunction_eq_zero_of_ne_genericPoint ℂ x hx)) =
      reducedPointClass (DimensionFunction.ofLocallyOfFiniteType ℂ Y p) (f x)
        (image_dimension_zero p f hf x hx) := by
  unfold reducedPointClass
  rw [rationalChowFinitePushforward_classMap]
  apply congrArg (rationalClassMap _ 0)
  apply Subtype.ext
  change finitePushforward ℚ f (fundamentalCycle ℚ (pointSupport _ x)) = _
  rw [finitePushforward_fundamentalCycle, imageSubscheme_eq_pointSupport,
    finitePushforwardDegree_eq_residueFieldDegree, ambientGenericPoint_pointSupport,
    residueDegree_one p f hf x hx, one_smul]

include hf in
theorem image_point_class_eq (x y : projectiveLine ℂ)
    (hx : x ≠ genericPoint (projectiveLine ℂ)) (hy : y ≠ genericPoint (projectiveLine ℂ)) :
    reducedPointClass (DimensionFunction.ofLocallyOfFiniteType ℂ Y p) (f x)
        (image_dimension_zero p f hf x hx) =
      reducedPointClass (DimensionFunction.ofLocallyOfFiniteType ℂ Y p) (f y)
        (image_dimension_zero p f hf y hy) := by
  rw [← pushforward_point p f hf x hx, ← pushforward_point p f hf y hy]
  exact congrArg (rationalChowFinitePushforward ℂ p f 0)
    (source_class_eq _ (dimension_congr _ _ hf) x y _ _)

include hf in
/-- Endpoint form with named target points, allowing the chart equations
to be used before forming their dependent degree-zero classes. -/
theorem endpoint_classes {a b : Y} (ha : f (projectiveLineZero ℂ) = a)
    (hb : f (projectiveLineInfinity ℂ) = b) :
    ∃ (ha₀ : DimensionFunction.ofLocallyOfFiniteType ℂ Y p a = 0)
      (hb₀ : DimensionFunction.ofLocallyOfFiniteType ℂ Y p b = 0),
      reducedPointClass _ a ha₀ = reducedPointClass _ b hb₀ := by
  subst a b
  exact ⟨_, _, image_point_class_eq p f hf _ _
    (ProjectiveLineSquareChow.zero_ne_genericPoint ℂ) (Infinity.ne_genericPoint ℂ)⟩

end HodgeConjecture.ProjectiveLinePointTransport
