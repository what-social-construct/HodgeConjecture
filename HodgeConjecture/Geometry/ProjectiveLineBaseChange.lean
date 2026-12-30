module

public import HodgeConjecture.Geometry.LocalPullback
public import HodgeConjecture.Geometry.ProjectiveLinePoints
public import Mathlib.AlgebraicGeometry.Morphisms.Integral

/-!
# Base change of the glued projective line

Coefficient change on both polynomial charts descends through Laurent
inversion. The chart inverse images are identified by the condition
that the coordinate is invertible on the overlap.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ProjectiveLineBaseChange

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

variable {k K : Type u} [CommRing k] [CommRing K] (φ : k →+* K)

/-- Coefficient change on either standard chart. -/
def chart : Spec (.of (Polynomial K)) ⟶ Spec (.of (Polynomial k)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ))

/-- The polynomial coefficient square is a scheme pullback. -/
theorem chart_square :
    IsPullback (chart φ) (projectiveLineAffineStructureMorphism K)
      (projectiveLineAffineStructureMorphism k) (Spec.map (CommRingCat.ofHom φ)) := by
  algebraize [φ, Polynomial.mapRingHom φ]
  exact (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout k K (Polynomial k) (Polynomial K))).flip

private def laurent : LaurentPolynomial k →+* LaurentPolynomial K :=
  AddMonoidAlgebra.mapRingHom ℤ φ

@[simp] private theorem laurent_C (c : k) :
    laurent φ (LaurentPolynomial.C c) = LaurentPolynomial.C (φ c) := by
  exact AddMonoidAlgebra.mapRingHom_single φ 0 c

@[simp] private theorem laurent_T (n : ℤ) :
    laurent φ (LaurentPolynomial.T n) = LaurentPolynomial.T n := by
  change AddMonoidAlgebra.mapRingHom ℤ φ (AddMonoidAlgebra.single n 1) =
    AddMonoidAlgebra.single n 1
  rw [AddMonoidAlgebra.mapRingHom_single, map_one]

private def overlap : Spec (.of (LaurentPolynomial K)) ⟶ Spec (.of (LaurentPolynomial k)) :=
  Spec.map (CommRingCat.ofHom (laurent φ))

@[reassoc]
private theorem overlap_chart :
    overlap φ ≫ projectiveLinePuncturedChart k = projectiveLinePuncturedChart K ≫ chart φ := by
  unfold overlap projectiveLinePuncturedChart chart
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro c
    simp
  · simp

@[reassoc]
private theorem overlap_inversion :
    overlap φ ≫ (projectiveLineInversionIso k).hom =
      (projectiveLineInversionIso K).hom ≫ overlap φ := by
  change Spec.map (CommRingCat.ofHom (laurent φ)) ≫
      Spec.map (CommRingCat.ofHom (LaurentPolynomial.invert (R := k)).toRingHom) =
    Spec.map (CommRingCat.ofHom (LaurentPolynomial.invert (R := K)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (laurent φ))
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply AddMonoidAlgebra.ringHom_ext
  · intro c
    change laurent φ (LaurentPolynomial.invert (LaurentPolynomial.C c)) =
      LaurentPolynomial.invert (laurent φ (LaurentPolynomial.C c))
    simp
  · intro n
    change laurent φ (LaurentPolynomial.invert (LaurentPolynomial.T n)) =
      LaurentPolynomial.invert (laurent φ (LaurentPolynomial.T n))
    simp

theorem overlap_compat :
    projectiveLinePuncturedChart K ≫ chart φ ≫ projectiveLineXChart k =
      (projectiveLineInversionIso K).hom ≫ projectiveLinePuncturedChart K ≫
        chart φ ≫ projectiveLineYChart k := by
  rw [← overlap_chart_assoc, projectiveLineOverlap_compat, overlap_inversion_assoc,
    overlap_chart_assoc]

theorem overlap_compat_reverse :
    projectiveLinePuncturedChart K ≫ chart φ ≫ projectiveLineYChart k =
      (projectiveLineInversionIso K).inv ≫ projectiveLinePuncturedChart K ≫
        chart φ ≫ projectiveLineXChart k := by
  rw [← cancel_epi (projectiveLineInversionIso K).hom]
  simpa only [Category.assoc, Iso.hom_inv_id_assoc] using (overlap_compat φ).symm

/-- Descent of the chart maps together with both chart identities. -/
def mapWithCharts :
    {f : projectiveLine K ⟶ projectiveLine k //
      ∀ i : (projectiveLineGluingData K).J,
        (projectiveLineGluingData K).ι i ≫ f =
          chart φ ≫ (projectiveLineGluingData k).ι i} := by
  let D := projectiveLineGluingData K
  let E := projectiveLineGluingData k
  refine ⟨Multicoequalizer.desc D.toGlueData.diagram _
    (fun i => chart φ ≫ E.ι i) ?_,
    fun i => Multicoequalizer.π_desc (I := D.toGlueData.diagram) _ _ _ i⟩
  rintro ⟨⟨i⟩, ⟨j⟩⟩
  change D.f ⟨i⟩ ⟨j⟩ ≫ chart φ ≫ E.ι ⟨i⟩ =
    D.t ⟨i⟩ ⟨j⟩ ≫ D.f ⟨j⟩ ⟨i⟩ ≫ chart φ ≫ E.ι ⟨j⟩
  cases i <;> cases j
  · simp [D, projectiveLineGluingData, CategoryTheory.GlueData.ofGlueData',
      CategoryTheory.GlueData'.f', projectiveLineGluingData']
  · simpa [D, E, projectiveLineGluingData, CategoryTheory.GlueData.ofGlueData',
      CategoryTheory.GlueData'.f', projectiveLineGluingData', projectiveLineXChart,
      projectiveLineYChart, projectiveLineXIndex, projectiveLineYIndex,
      CategoryTheory.eqToHom_comp_iff] using! overlap_compat φ
  · simpa [D, E, projectiveLineGluingData, CategoryTheory.GlueData.ofGlueData',
      CategoryTheory.GlueData'.f', projectiveLineGluingData', projectiveLineXChart,
      projectiveLineYChart, projectiveLineXIndex, projectiveLineYIndex,
      CategoryTheory.eqToHom_comp_iff] using! overlap_compat_reverse φ
  · simp [D, projectiveLineGluingData, CategoryTheory.GlueData.ofGlueData',
      CategoryTheory.GlueData'.f', projectiveLineGluingData']

/-- The coefficient map between the original glued projective lines. -/
def map : projectiveLine K ⟶ projectiveLine k := (mapWithCharts φ).1

@[reassoc (attr := simp)]
theorem xChart_map :
    projectiveLineXChart K ≫ map φ = chart φ ≫ projectiveLineXChart k :=
  (mapWithCharts φ).2 (projectiveLineXIndex K)

@[reassoc (attr := simp)]
theorem yChart_map :
    projectiveLineYChart K ≫ map φ = chart φ ≫ projectiveLineYChart k :=
  (mapWithCharts φ).2 (projectiveLineYIndex K)

private theorem yChart_mem_x {R : Type u} [CommRing R] (a : Spec (.of (Polynomial R))) :
    projectiveLineYChart R a ∈ Set.range (projectiveLineXChart R).base ↔
      (Polynomial.X : Polynomial R) ∉ a.asIdeal := by
  rw [← mem_range_projectiveLineOverlapYInclusion_iff]
  constructor
  · rintro ⟨b, h⟩
    obtain ⟨z, _, hz⟩ := (projectiveLineXChart_base_eq_projectiveLineYChart_base_iff R b a).mp h
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨projectiveLinePuncturedChart R z,
      (projectiveLineXChart_base_eq_projectiveLineYChart_base_iff R _ _).mpr ⟨z, rfl, hz⟩⟩

private theorem xChart_mem_y {R : Type u} [CommRing R] (a : Spec (.of (Polynomial R))) :
    projectiveLineXChart R a ∈ Set.range (projectiveLineYChart R).base ↔
      (Polynomial.X : Polynomial R) ∉ a.asIdeal := by
  rw [← mem_range_projectiveLinePuncturedChart_iff]
  constructor
  · rintro ⟨b, h⟩
    obtain ⟨z, hz, _⟩ := (projectiveLineXChart_base_eq_projectiveLineYChart_base_iff R a b).mp h.symm
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨projectiveLineOverlapYInclusion R z,
      ((projectiveLineXChart_base_eq_projectiveLineYChart_base_iff R _ _).mpr ⟨z, hz, rfl⟩).symm⟩

private theorem chart_X (a : Spec (.of (Polynomial K))) :
    (Polynomial.X : Polynomial k) ∉ (chart φ a).asIdeal ↔
      (Polynomial.X : Polynomial K) ∉ a.asIdeal := by
  change Polynomial.map φ Polynomial.X ∉ a.asIdeal ↔ _
  rw [Polynomial.map_X]

theorem preimage_xChart :
    map φ ⁻¹ᵁ (projectiveLineXChart k).opensRange = (projectiveLineXChart K).opensRange := by
  ext x
  change map φ x ∈ Set.range (projectiveLineXChart k).base ↔
    x ∈ Set.range (projectiveLineXChart K).base
  rcases projectiveLine_charts_cover K x with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [← Scheme.Hom.comp_apply, xChart_map]
    exact iff_of_true ⟨chart φ a, rfl⟩ ⟨a, rfl⟩
  · rw [← Scheme.Hom.comp_apply, yChart_map, Scheme.Hom.comp_apply,
      yChart_mem_x, yChart_mem_x, chart_X]

theorem preimage_yChart :
    map φ ⁻¹ᵁ (projectiveLineYChart k).opensRange = (projectiveLineYChart K).opensRange := by
  ext x
  change map φ x ∈ Set.range (projectiveLineYChart k).base ↔
    x ∈ Set.range (projectiveLineYChart K).base
  rcases projectiveLine_charts_cover K x with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [← Scheme.Hom.comp_apply, xChart_map, Scheme.Hom.comp_apply,
      xChart_mem_y, xChart_mem_y, chart_X]
  · rw [← Scheme.Hom.comp_apply, yChart_map]
    exact iff_of_true ⟨chart φ a, rfl⟩ ⟨a, rfl⟩

/-- The preimage of the first chart is the first chart as a scheme. -/
theorem xChart_square :
    IsPullback (chart φ) (projectiveLineXChart K) (projectiveLineXChart k) (map φ) :=
  IsOpenImmersion.isPullback _ _ _ _ (xChart_map φ) (preimage_xChart φ)

/-- The preimage of the second chart is the second chart as a scheme. -/
theorem yChart_square :
    IsPullback (chart φ) (projectiveLineYChart K) (projectiveLineYChart k) (map φ) :=
  IsOpenImmersion.isPullback _ _ _ _ (yChart_map φ) (preimage_yChart φ)

/-- Formation of the glued projective line commutes with arbitrary coefficient change. -/
theorem square :
    IsPullback (map φ) (projectiveLine K ↘ Spec (.of K))
      (projectiveLine k ↘ Spec (.of k)) (Spec.map (CommRingCat.ofHom φ)) := by
  refine LocalPullback.of_cover _ _ _ _ (projectiveLineOpenCover k)
    (fun _ ↦ Spec (.of (Polynomial K)))
    (fun i ↦ (projectiveLineGluingData K).ι i)
    (fun _ ↦ chart φ) ?_ ?_
  · rintro ⟨i⟩
    cases i
    · exact xChart_square φ
    · exact yChart_square φ
  · rintro ⟨i⟩
    cases i
    · change IsPullback (chart φ) (projectiveLineXChart K ≫ _) (projectiveLineXChart k ≫ _) _
      rw [projectiveLineXChart_comp_structureMorphism, projectiveLineXChart_comp_structureMorphism]
      exact chart_square φ
    · change IsPullback (chart φ) (projectiveLineYChart K ≫ _) (projectiveLineYChart k ≫ _) _
      rw [projectiveLineYChart_comp_structureMorphism, projectiveLineYChart_comp_structureMorphism]
      exact chart_square φ

end HodgeConjecture.ProjectiveLineBaseChange
