module

public import HodgeConjecture.Realization.Etale.LineKummer

/-!
# Exactness of clutching for the two standard charts

Changes of chart trivializations have zero boundary. For units, every
degree-one class on the complex projective line comes from the overlap.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleLine

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
open EtaleCohomology EtaleTate

attribute [local instance] grothendieck

/-- The first restriction minus the second is killed by clutching. -/
theorem boundary_difference (F : SiteSheaf) (x y : F.obj.obj (op Chart)) :
    boundary F (F.obj.map (projectiveLinePuncturedChart ℂ).op x -
      F.obj.map (projectiveLineOverlapYInclusion ℂ).op y) = 0 := by
  obtain ⟨u, rfl⟩ := (freeSections Chart F).surjective x
  obtain ⟨v, rfl⟩ := (freeSections Chart F).surjective y
  have h : charts.f ≫ biprod.desc u v = free.map (projectiveLinePuncturedChart ℂ) ≫ u -
      free.map (projectiveLineOverlapYInclusion ℂ) ≫ v := by
    dsimp only [charts]
    rw [biprod.lift_desc, Preadditive.neg_comp, sub_eq_add_neg]
  rw [boundary_apply, ← freeSections_pull, ← freeSections_pull,
    ← show ∀ (a b : free.obj Overlap ⟶ F), freeSections Overlap F (a - b) =
      freeSections Overlap F a - freeSections Overlap F b from map_sub (freeSectionsAdd F Overlap),
    ← h, Equiv.symm_apply_apply, ← Ext.mk₀_comp_mk₀]
  exact charts_shortExact.extClass_comp_assoc (Ext.mk₀ (biprod.desc u v))

/-- Vanishing of H¹ of the units on both affine charts gives surjectivity. -/
theorem units_boundary_surjective : Function.Surjective (boundary bigUnits) := by
  intro z
  let e : Ext.{1} charts.X₂ bigUnits 1 ≃+ H bigUnits 1 Chart × H bigUnits 1 Chart :=
    Ext.biprodAddEquiv
  have : Subsingleton (H bigUnits 1 Chart) := chart_subsingleton
  have hz : (Ext.mk₀ charts.g).comp z (zero_add 1) = 0 := e.injective (Subsingleton.elim _ _)
  obtain ⟨w, hw⟩ := Ext.contravariant_sequence_exact₃ charts_shortExact bigUnits z hz
    (n₀ := 0) (add_zero 1)
  obtain ⟨u, rfl⟩ := Ext.addEquiv₀.symm.surjective w
  refine ⟨freeSections Overlap bigUnits u, ?_⟩
  rw [boundary_apply, Equiv.symm_apply_apply]
  exact hw

end HodgeConjecture.EtaleLine
