module

public import HodgeConjecture.Geometry.QuadricContraction

/-!
# A continuous deformation from the smooth quadrics to the cone

In the Segre matrix, rescale the component along the Hermitian projection
onto the first factor by s. The trace is multiplied by s, so the original
trace gives the homogeneous coordinate 2w even at s = 0. The resulting
map on projective points is bijective for every nonzero s. At zero it
contracts exactly the conjugation graph.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.QuadricFamily

open ProjectiveLineComplexPoints QuadricRulings QuadricVanishingSphere QuadricContraction
open ProjectiveLineConjugation (pointMap)
open Matrix

/-- Rescale the trace component, fixing the traceless part relative to p. -/
def rescale (s : ℂ) (p : Point) (M : Mat) : Mat :=
  M + ((s - 1) * M.trace) • projection p

@[simp] theorem rescale_zero (p : Point) (M : Mat) : rescale 0 p M = traceless p M := by
  simp [rescale, traceless, sub_eq_add_neg]

@[simp] theorem rescale_one (p : Point) (M : Mat) : rescale 1 p M = M := by
  simp [rescale]

@[simp] theorem trace_rescale (s : ℂ) (p : Point) (M : Mat) :
    (rescale s p M).trace = s * M.trace := by
  simp [rescale, trace_add, trace_smul]
  ring

theorem rescale_mul (s t : ℂ) (p : Point) (M : Mat) :
    rescale s p (rescale t p M) = rescale (s * t) p M := by
  rw [rescale, trace_rescale, rescale, rescale, add_assoc, ← add_smul]
  congr 2
  ring

theorem rescale_smul (s : ℂ) (p : Point) (c : ℂ) (M : Mat) :
    rescale s p (c • M) = c • rescale s p M := by
  rw [rescale, rescale, trace_smul, smul_eq_mul, smul_add, smul_smul, mul_left_comm (s - 1) c]

/-- Homogeneous coordinates on the fiber with parameter s². -/
def deform (s : ℂ) (p : Point) (M : Mat) : Space :=
  let N := rescale s p M
  (((N 0 1 + N 1 0) / 2, Complex.I * (N 0 1 - N 1 0) / 2),
    ((N 0 0 - N 1 1) / 2, M.trace / 2))

@[simp] theorem deform_zero (p : Point) (M : Mat) : deform 0 p M = contract p M := by
  have ht := trace_traceless p M
  rw [trace, Fin.sum_univ_two] at ht
  simp only [diag_apply] at ht
  simp [deform, contract]
  linear_combination -ht / 2

theorem deform_smul (s : ℂ) (p : Point) (c : ℂ) (M : Mat) :
    deform s p (c • M) = c • deform s p M := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp [deform, rescale_smul, trace_smul] <;> ring

theorem continuous_deform : Continuous (fun z : ℂ × Point × Mat ↦ deform z.1 z.2.1 z.2.2) := by
  have ht : Continuous (fun z : ℂ × Point × Mat ↦ z.2.2.trace) := continuous_snd.snd.matrix_trace
  have hn : Continuous (fun z : ℂ × Point × Mat ↦ rescale z.1 z.2.1 z.2.2) :=
    continuous_snd.snd.add (((continuous_fst.sub continuous_const).mul ht).smul
      (continuous_projection.comp continuous_snd.fst))
  exact (((hn.matrix_elem 0 1).add (hn.matrix_elem 1 0)).div_const 2).prodMk
    ((continuous_const.mul ((hn.matrix_elem 0 1).sub (hn.matrix_elem 1 0))).div_const 2)
    |>.prodMk ((((hn.matrix_elem 0 0).sub (hn.matrix_elem 1 1)).div_const 2).prodMk
      (ht.div_const 2))

theorem matrix_deform (s : ℂ) (p : Point) (M : Mat) :
    matrix s (deform s p M) = rescale s p M := by
  have ht := trace_rescale s p M
  rw [trace, Fin.sum_univ_two] at ht
  simp only [diag_apply] at ht
  rw [← Matrix.ext_iff]
  simp [matrix, deform, Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · linear_combination -ht / 2
  · linear_combination (rescale s p M 1 0 - rescale s p M 0 1) / 2 * Complex.I_sq
  · linear_combination (rescale s p M 0 1 - rescale s p M 1 0) / 2 * Complex.I_sq
  · linear_combination -ht / 2

/-- At s = 1 the parametrization is exactly the original Segre matrix. -/
@[simp] theorem matrix_deform_one (p : Point) (M : Mat) :
    matrix 1 (deform 1 p M) = M := by rw [matrix_deform, rescale_one]

private theorem rescale_first (s : ℂ) (p q : Point) :
    ∃ b : Fin 2 → ℂ, rescale s p (segre p q) = vecMulVec (representative p) b := by
  rw [rescale, projection, smul_smul, segre, segre, ← vecMulVec_smul, ← vecMulVec_add]
  exact ⟨_, rfl⟩

theorem deform_mem (s : ℂ) (p q : Point) :
    deform s p (segre p q) ∈ quadric (s ^ 2) := by
  obtain ⟨b, hb⟩ := rescale_first s p q
  rw [mem_quadric_iff_det, matrix_deform, hb, det_fin_two]
  simp only [vecMulVec_apply]
  ring

private theorem rescale_nonzero {s : ℂ} (hs : s ≠ 0) (p q : Point) :
    rescale s p (segre p q) ≠ 0 := by
  intro h
  have he := congrArg (rescale s⁻¹ p) h
  rw [rescale_mul, inv_mul_cancel₀ hs, rescale_one] at he
  exact segre_ne_zero p q (he.trans (by simp [rescale]))

theorem deform_ne_zero (s : ℂ) (p q : Point) : deform s p (segre p q) ≠ 0 := by
  by_cases hs : s = 0
  · rw [hs, deform_zero]
    exact cone_ne_zero p q
  · intro h
    apply rescale_nonzero hs p q
    rw [← matrix_deform, h]
    exact map_zero (matrixEquiv s hs)

/-- Tracing the conjugation graph in normalized matrix coordinates. -/
theorem deform_projection (s : ℝ) (p : Point) :
    deform s p (projection p) = (1 / 2 : ℂ) • patch s p := by
  by_cases hs : s = 0
  · rw [hs, Complex.ofReal_zero, deform_zero, contract_projection, patch_zero]
    simp [vertex]
  have h : matrix s (patch s p) = pencilMatrix s (vanishing s p) := by
    simp [matrix, pencilMatrix, patch, mul_comm]
  apply (matrixEquiv s (Complex.ofReal_ne_zero.mpr hs)).injective
  rw [map_smul]
  change matrix s (deform s p (projection p)) = (1 / 2 : ℂ) • matrix s (patch s p)
  rw [matrix_deform, h, pencilMatrix_vanishing, smul_smul, rescale,
    trace_projection, mul_one, sub_smul, one_smul, ← add_sub_assoc, add_sub_cancel_left, one_div,
    inv_mul_cancel_left₀ two_ne_zero]

/-- The entire conjugation graph traces the real vanishing sphere,
with the same nonzero projective scalar even at the singular parameter. -/
theorem deform_graph (s : ℝ) (p : Point) :
    deform s p (segre p (pointMap p)) =
      ((segre p (pointMap p)).trace / 2) • patch s p := by
  have h := congrArg (fun v : Space ↦ (segre p (pointMap p)).trace • v)
    (deform_projection s p)
  dsimp only at h
  rw [← deform_smul, projection, smul_inv_smul₀ (trace_segre_ne p), smul_smul,
    ← mul_div_assoc, mul_one] at h
  exact h

/-- Away from zero, rescaling preserves the first projective coordinate. -/
theorem rescale_segre {s : ℂ} (hs : s ≠ 0) (p q : Point) :
    ∃ t : Point, ∃ c : ℂ, c ≠ 0 ∧ rescale s p (segre p q) = c • segre p t := by
  obtain ⟨b, hb⟩ := rescale_first s p q
  have hn : b ≠ 0 := fun h ↦ rescale_nonzero hs p q (by rw [hb, h, vecMulVec_zero])
  obtain ⟨t, c, hc, rfl⟩ := exists_smul_representative hn
  exact ⟨t, c, hc, hb.trans (vecMulVec_smul _ _ _)⟩

/-- On every smooth fiber the homogeneous parametrization separates
projective points. -/
theorem deform_eq_iff {s : ℂ} (hs : s ≠ 0) (p q r t : Point) :
    (∃ c : ℂ, c ≠ 0 ∧ deform s p (segre p q) = c • deform s r (segre r t)) ↔
      p = r ∧ q = t := by
  constructor
  · rintro ⟨c, _, he⟩
    have hm := congrArg (matrixEquiv s hs) he
    rw [map_smul] at hm
    change matrix s (deform s p (segre p q)) = c • matrix s (deform s r (segre r t)) at hm
    rw [matrix_deform, matrix_deform] at hm
    obtain ⟨u, d, hd, hu⟩ := rescale_segre hs p q
    obtain ⟨v, e, _, hv⟩ := rescale_segre hs r t
    have hp : p = r := by
      rw [hu, hv, smul_smul] at hm
      exact (smul_segre_unique hd hm).1
    subst r
    have h := congrArg (rescale s⁻¹ p) hm
    rw [rescale_mul, rescale_smul, rescale_mul, inv_mul_cancel₀ hs, rescale_one, rescale_one] at h
    exact segre_unique h
  · rintro ⟨rfl, rfl⟩
    exact ⟨1, one_ne_zero, (one_smul ℂ _).symm⟩

/-- The same family covers the entire fiber for every complex parameter. -/
theorem deform_surjective {s : ℂ} {v : Space} (hv : v ∈ quadric (s ^ 2)) (hne : v ≠ 0) :
    ∃ p q : Point, ∃ c : ℂ, c ≠ 0 ∧ v = c • deform s p (segre p q) := by
  by_cases hs : s = 0
  · subst s
    rw [zero_pow two_ne_zero] at hv
    simpa only [deform_zero, cone] using cone_surjective hv hne
  obtain ⟨a, b, ha, hb, he⟩ := (mem_quadric_iff_segre hs v).mp ⟨hv, hne⟩
  obtain ⟨p, q, c, hc, hm⟩ := exists_smul_segre (vecMulVec_ne_zero ha hb)
  obtain ⟨t, d, hd, ht⟩ := rescale_segre (inv_ne_zero hs) p q
  have h := congrArg (rescale s p) ht
  rw [rescale_mul, mul_inv_cancel₀ hs, rescale_one, rescale_smul] at h
  refine ⟨p, t, c * d, mul_ne_zero hc hd, ?_⟩
  apply (matrixEquiv s hs).injective
  rw [map_smul]
  change matrix s v = (c * d) • matrix s (deform s p (segre p t))
  rw [he, hm, h, smul_smul, matrix_deform]

end HodgeConjecture.QuadricFamily

end
