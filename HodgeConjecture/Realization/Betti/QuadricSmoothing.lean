module

public import HodgeConjecture.Geometry.QuadricFamily
public import HodgeConjecture.Realization.Betti.QuadricCone

/-!
# Continuous projective specialization of the smooth quadrics to the cone

The parameter s and both projective coordinates vary jointly. The map
from the fixed product is a homeomorphism onto the fiber at s² when s
is nonzero. At s = 1 it uses the original Segre chart. At other parameters
the trace rescaling may change the second coordinate. The map at s = 0
is the contraction, and on the real parameter axis the conjugation graph
parametrizes the shrinking sphere.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.QuadricSmoothing

open CategoryTheory ProjectiveLineComplexPoints ProjectiveLineProductBetti
open ProjectiveLineProductFiberSupportedClass (firstMap secondMap)
open ProjectiveLineProductGraph (graph)
open ProjectiveLineConjugation (pointMap)
open QuadricRulings QuadricContraction QuadricProjectiveSpace QuadricVanishingSphere
open QuadricFamily QuadricCone
open QuadricMonodromy (coordinates coordinates_apply Represents)

private theorem continuous_deform_chart :
    Continuous (fun z : ℂ × Point × Point ↦
      proj (deform z.1 z.2.1 (segre z.2.1 z.2.2))) := by
  have hn (s : ℂ) (p q : Point) (c : ℂ) (hc : c ≠ 0) :
      deform s p (c • segre p q) ≠ 0 := by
    rw [deform_smul]
    exact smul_ne_zero hc (deform_ne_zero s p q)
  apply SegreContinuous.descend (f := fun s p M ↦ proj (deform s p M))
  · intro s p q c hc
    exact (proj_eq_iff (hn s p q c hc) (deform_ne_zero s p q)).mpr
      ⟨c, hc, deform_smul _ _ _ _⟩
  · intro s p q c hc
    exact ContinuousAt.comp (f := fun z : ℂ × Point × Mat ↦ deform z.1 z.2.1 z.2.2)
      (g := proj) (x := (s, p, c • segre p q)) (continuousAt_proj (hn s p q c hc))
      continuous_deform.continuousAt

private theorem continuous_in_coordinates (f : ℂ → Point → Point → Target)
    (hf : Continuous (fun z : ℂ × Point × Point ↦ f z.1 z.2.1 z.2.2)) :
    Continuous (fun z : ℂ × ProductSpace ↦ f z.1 (firstMap z.2) (secondMap z.2)) :=
  hf.comp (continuous_fst.prodMk (coordinates.continuous.comp continuous_snd))

theorem continuous_proj_deform :
    Continuous (fun z : ℂ × ProductSpace ↦
      proj (deform z.1 (firstMap z.2) (segre (firstMap z.2) (secondMap z.2)))) :=
  continuous_in_coordinates (fun s p q ↦ proj (deform s p (segre p q))) continuous_deform_chart

/-- The continuous map from the fixed product to the fiber at s². -/
def family (s : ℂ) : ProductSpace ⟶ TopCat.of (Fiber (s ^ 2)) :=
  TopCat.ofHom ⟨fun x ↦ ⟨proj (deform s (firstMap x) (segre (firstMap x) (secondMap x))),
    ⟨_, deform_mem _ _ _, deform_ne_zero _ _ _, rfl⟩⟩,
    (continuous_proj_deform.comp ((continuous_const (y := s)).prodMk continuous_id)).subtype_mk _⟩

theorem family_val (s : ℂ) (x : ProductSpace) :
    (family s x).val = proj (deform s (firstMap x) (segre (firstMap x) (secondMap x))) := rfl

/-- Continuity in the common ambient projective model, including s = 0. -/
theorem continuous_family :
    Continuous (fun z : ℂ × ProductSpace ↦ (family z.1 z.2).val) :=
  continuous_proj_deform

theorem family_surjective (s : ℂ) : Function.Surjective (family s) := by
  rintro ⟨_, v, hv, hn, rfl⟩
  obtain ⟨p, q, c, hc, he⟩ := deform_surjective hv hn
  have hpq := coordinates.apply_symm_apply (p, q)
  rw [coordinates_apply, Prod.mk.injEq] at hpq
  refine ⟨coordinates.symm (p, q), Subtype.ext ?_⟩
  rw [family_val, hpq.1, hpq.2]
  exact ((proj_eq_iff hn (deform_ne_zero s p q)).mpr ⟨c, hc, he⟩).symm

theorem family_injective {s : ℂ} (hs : s ≠ 0) : Function.Injective (family s) := by
  intro x y h
  apply coordinates.injective
  rw [coordinates_apply, coordinates_apply, Prod.mk.injEq]
  rw [← Subtype.val_inj, family_val, family_val,
    proj_eq_iff (deform_ne_zero _ _ _) (deform_ne_zero _ _ _), deform_eq_iff hs] at h
  exact h

/-- Every smooth projective fiber is homeomorphic to the original product. -/
def smoothHomeomorph (s : ℂ) (hs : s ≠ 0) : ProductSpace ≃ₜ Fiber (s ^ 2) := by
  letI : CompactSpace ProductSpace := coordinates.symm.compactSpace
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (family s) ⟨family_injective hs, family_surjective s⟩)
    (family s).hom.continuous

@[simp] theorem smoothHomeomorph_apply (s : ℂ) (hs : s ≠ 0) (x : ProductSpace) :
    smoothHomeomorph s hs x = family s x := rfl

theorem family_zero (x : ProductSpace) : (family 0 x).val = (coneMap x).val := by
  rw [family_val, deform_zero, coneMap_val, cone]

/-- The only multiple fiber at zero is the conjugation graph. -/
theorem family_zero_fibers (x y : ProductSpace) :
    family 0 x = family 0 y ↔
      x = y ∨ x ∈ QuadricGraphNeighborhood.A ∧ y ∈ QuadricGraphNeighborhood.A := by
  rw [← coneMap_fibers, ← Subtype.val_inj, family_zero, family_zero, Subtype.val_inj]

/-- At s = 1 the point is represented by the original Segre matrix. -/
theorem family_one_iff {v : Space} (hv : v ≠ 0) (x : ProductSpace) :
    proj v = (family 1 x).val ↔ Represents 1 v x := by
  rw [family_val, proj_eq_iff hv (deform_ne_zero _ _ _), Represents]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  rw [← (matrixEquiv 1 one_ne_zero).injective.eq_iff, map_smul]
  change matrix 1 v = c • matrix 1 (deform 1 (firstMap x) (segre (firstMap x) (secondMap x))) ↔ _
  rw [matrix_deform_one]

/-- The conjugation graph sweeps out the real vanishing sphere, including its
collapse to the projective vertex at zero. -/
theorem family_graph (s : ℝ) (p : Point) :
    (family s (graph pointMap p)).val = proj (patch s p) := by
  have hp : coordinates (graph pointMap p) = (p, pointMap p) :=
    QuadricGraphNeighborhood.coordinates_graph p
  rw [coordinates_apply, Prod.mk.injEq] at hp
  have hn : patch s p ≠ 0 := by simp [patch]
  rw [family_val, hp.1, hp.2]
  exact (proj_eq_iff (deform_ne_zero _ _ _) hn).mpr
    ⟨_, div_ne_zero (trace_segre_ne p) two_ne_zero, deform_graph s p⟩

end HodgeConjecture.QuadricSmoothing

end
