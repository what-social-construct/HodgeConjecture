module

public import HodgeConjecture.Geometry.QuadricRulings
public import HodgeConjecture.Geometry.QuadricVanishingSphere

/-!
# Contracting the conjugation graph to the vertex of the quadric cone

For each first Segre coordinate p, subtract the trace times the Hermitian
projection onto p. This makes the matrix traceless while keeping its columns
in the same line. Store half of the trace as the last homogeneous coordinate.
The original matrix can be reconstructed once p is known.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.QuadricContraction

open ProjectiveLineComplexPoints QuadricRulings QuadricVanishingSphere
open ProjectiveLineConjugation (pointMap)
open Matrix

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

/-- The traceless matrix with the same column constraint as M. -/
def traceless (p : Point) (M : Mat) : Mat := M - M.trace • projection p

/-- Coordinates on the cone, retaining the original trace as 2w. -/
def contract (p : Point) (M : Mat) : Space :=
  let N := traceless p M
  (((N 0 1 + N 1 0) / 2, Complex.I * (N 0 1 - N 1 0) / 2), (N 0 0, M.trace / 2))

/-- The homogeneous representative of the contracted Segre point. -/
def cone (p q : Point) : Space := contract p (segre p q)

theorem traceless_smul (p : Point) (c : ℂ) (M : Mat) :
    traceless p (c • M) = c • traceless p M := by
  rw [traceless, traceless, trace_smul, smul_eq_mul, smul_sub, smul_smul]

theorem contract_smul (p : Point) (c : ℂ) (M : Mat) :
    contract p (c • M) = c • contract p M := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp [contract, traceless_smul, trace_smul] <;> ring

theorem continuous_contract : Continuous (fun z : Point × Mat ↦ contract z.1 z.2) := by
  have ht : Continuous (fun z : Point × Mat ↦ z.2.trace) := continuous_snd.matrix_trace
  have hn : Continuous (fun z : Point × Mat ↦ traceless z.1 z.2) :=
    continuous_snd.sub (ht.smul (continuous_projection.comp continuous_fst))
  exact (((hn.matrix_elem 0 1).add (hn.matrix_elem 1 0)).div_const 2).prodMk
    ((continuous_const.mul ((hn.matrix_elem 0 1).sub (hn.matrix_elem 1 0))).div_const 2)
    |>.prodMk ((hn.matrix_elem 0 0).prodMk (ht.div_const 2))

@[simp] theorem trace_traceless (p : Point) (M : Mat) : (traceless p M).trace = 0 := by
  simp [traceless, trace_sub, trace_smul]

theorem matrix_contract (p : Point) (M : Mat) :
    matrix 0 (contract p M) = traceless p M := by
  have ht := trace_traceless p M
  rw [Matrix.trace, Fin.sum_univ_two] at ht
  simp only [diag_apply] at ht
  rw [← Matrix.ext_iff]
  simp [matrix, contract, Fin.forall_fin_two]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (traceless p M 1 0 - traceless p M 0 1) / 2 * Complex.I_sq
  · linear_combination (traceless p M 0 1 - traceless p M 1 0) / 2 * Complex.I_sq
  · linear_combination -ht

/-- Given the first projective coordinate, the linear inverse of contraction. -/
def expand (p : Point) (v : Space) : Mat := matrix 0 v + (2 * v.2.2) • projection p

theorem matrix_zero_smul (c : ℂ) (v : Space) :
    matrix 0 (c • v) = c • matrix 0 v := by
  rw [← Matrix.ext_iff]
  simp [matrix, Fin.forall_fin_two]
  repeat' apply And.intro
  all_goals ring

theorem expand_smul (p : Point) (c : ℂ) (v : Space) :
    expand p (c • v) = c • expand p v := by
  rw [expand, expand, matrix_zero_smul, smul_add, smul_smul]
  change _ + (2 * (c * v.2.2)) • projection p = _
  rw [mul_left_comm 2 c]

@[simp] theorem expand_zero (p : Point) : expand p 0 = 0 := by
  rw [expand, ← Matrix.ext_iff]
  simp [matrix, Fin.forall_fin_two]

@[simp] theorem expand_contract (p : Point) (M : Mat) : expand p (contract p M) = M := by
  rw [expand, matrix_contract]
  change traceless p M + (2 * (M.trace / 2)) • projection p = M
  rw [mul_div_cancel₀ _ two_ne_zero, traceless, sub_add_cancel]

@[simp] theorem trace_expand (p : Point) (v : Space) : (expand p v).trace = 2 * v.2.2 := by
  have ht : (matrix 0 v).trace = 0 := by simp [trace, matrix, Fin.sum_univ_two]
  rw [expand, trace_add, ht, trace_smul, trace_projection, smul_eq_mul, mul_one, zero_add]

@[simp] theorem contract_expand (p : Point) (v : Space) : contract p (expand p v) = v := by
  have ht : traceless p (expand p v) = matrix 0 v := by
    rw [traceless, trace_expand, expand, add_sub_cancel_right]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp [contract, ht, matrix]
  linear_combination -v.1.2 * Complex.I_sq

theorem cone_ne_zero (p q : Point) : cone p q ≠ 0 := by
  intro h
  have he := congrArg (expand p) h
  rw [cone, expand_contract, expand_zero] at he
  exact segre_ne_zero p q he

/-- Each column lies in the line represented by p. -/
private def HasFirst (p : Point) (M : Mat) : Prop :=
  ∃ b : Fin 2 → ℂ, M = vecMulVec (representative p) b

private theorem HasFirst.smul {p : Point} {M : Mat} (hm : HasFirst p M) (c : ℂ) :
    HasFirst p (c • M) := by
  obtain ⟨b, rfl⟩ := hm
  exact ⟨c • b, (vecMulVec_smul c _ _).symm⟩

private theorem HasFirst.add {p : Point} {M N : Mat} (hm : HasFirst p M) (hn : HasFirst p N) :
    HasFirst p (M + N) := by
  obtain ⟨b, rfl⟩ := hm
  obtain ⟨a, rfl⟩ := hn
  exact ⟨b + a, (vecMulVec_add _ _ _).symm⟩

private theorem HasFirst.det_eq_zero {p : Point} {M : Mat} (hm : HasFirst p M) :
    M.det = 0 := by
  obtain ⟨b, rfl⟩ := hm
  simp only [det_fin_two, vecMulVec_apply]
  ring

private theorem HasFirst.eq_smul_segre {p : Point} {M : Mat} (hm : HasFirst p M)
    (h : M ≠ 0) : ∃ q : Point, ∃ c : ℂ, c ≠ 0 ∧ M = c • segre p q := by
  obtain ⟨b, rfl⟩ := hm
  have hb : b ≠ 0 := fun he ↦ h (by rw [he, vecMulVec_zero])
  obtain ⟨q, c, hc, rfl⟩ := exists_smul_representative hb
  exact ⟨q, c, hc, vecMulVec_smul _ _ _⟩

private theorem HasFirst.unique {p r : Point} {M : Mat} (hp : HasFirst p M)
    (hr : HasFirst r M) (h : M ≠ 0) : p = r := by
  obtain ⟨q, c, hc, hpq⟩ := hp.eq_smul_segre h
  obtain ⟨t, d, _, hrt⟩ := hr.eq_smul_segre h
  exact (smul_segre_unique hc (hpq.symm.trans hrt)).1

private theorem hasFirst_segre (p q : Point) : HasFirst p (segre p q) :=
  ⟨representative q, rfl⟩

private theorem hasFirst_projection (p : Point) : HasFirst p (projection p) :=
  (hasFirst_segre p (pointMap p)).smul _

private theorem hasFirst_cone (p q : Point) : HasFirst p (matrix 0 (cone p q)) := by
  rw [cone, matrix_contract, traceless, sub_eq_add_neg, ← neg_smul]
  exact (hasFirst_segre p q).add ((hasFirst_projection p).smul _)

theorem cone_mem (p q : Point) : cone p q ∈ quadric 0 := by
  simpa only [zero_pow two_ne_zero] using
    (mem_quadric_iff_det 0 (cone p q)).mpr (hasFirst_cone p q).det_eq_zero

/-- The traceless matrix vanishes precisely on the graph of conjugation. -/
theorem matrix_cone_zero_iff (p q : Point) :
    matrix 0 (cone p q) = 0 ↔ q = pointMap p := by
  rw [cone, matrix_contract, traceless, sub_eq_zero, projection, smul_smul]
  constructor
  · intro h
    exact (segre_unique h).2
  · rintro rfl
    rw [mul_inv_cancel₀ (trace_segre_ne p), one_smul]

/-- A single homogeneous representative for the vertex. -/
def vertex : Space := ((0, 0), (0, 1 / 2))

theorem contract_projection (p : Point) : contract p (projection p) = vertex := by
  simp [contract, traceless, vertex]

theorem cone_graph (p : Point) :
    cone p (pointMap p) = (segre p (pointMap p)).trace • vertex := by
  rw [cone, ← contract_projection p, ← contract_smul, projection, smul_inv_smul₀ (trace_segre_ne p)]

/-- Projectively the only multiple fiber is the conjugation graph. -/
theorem cone_eq_iff (p q r t : Point) :
    (∃ c : ℂ, c ≠ 0 ∧ cone p q = c • cone r t) ↔
      ((p = r ∧ q = t) ∨ (q = pointMap p ∧ t = pointMap r)) := by
  constructor
  · rintro ⟨c, hc, he⟩
    have hm : matrix 0 (cone p q) = c • matrix 0 (cone r t) := by
      rw [he, matrix_zero_smul]
    by_cases h : matrix 0 (cone p q) = 0
    · right
      refine ⟨(matrix_cone_zero_iff p q).mp h, (matrix_cone_zero_iff r t).mp ?_⟩
      rw [hm, smul_eq_zero] at h
      exact h.resolve_left hc
    · have hr : HasFirst r (matrix 0 (cone p q)) := by
        rw [hm]
        exact (hasFirst_cone r t).smul _
      have hpr := (hasFirst_cone p q).unique hr h
      subst r
      left
      have hs := congrArg (expand p) he
      rw [expand_smul, cone, cone, expand_contract, expand_contract] at hs
      exact segre_unique hs
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨1, one_ne_zero, (one_smul ℂ _).symm⟩
    · refine ⟨(segre p (pointMap p)).trace / (segre r (pointMap r)).trace,
        div_ne_zero (trace_segre_ne p) (trace_segre_ne r), ?_⟩
      rw [cone_graph, cone_graph, smul_smul, div_mul_cancel₀ _ (trace_segre_ne r)]

/-- Factor a singular matrix by using the nonsingular change of coordinates at s = 1. -/
private theorem exists_first (M : Mat) (hd : M.det = 0) : ∃ p : Point, HasFirst p M := by
  by_cases hz : M = 0
  · exact ⟨infinity, 0, by rw [hz, vecMulVec_zero]⟩
  obtain ⟨u, hu⟩ := (matrixEquiv 1 one_ne_zero).surjective M
  change matrix 1 u = M at hu
  have hv := (mem_quadric_iff_det 1 u).mpr (hu.symm ▸ hd)
  have hne : u ≠ 0 := by
    intro h
    apply hz
    rw [← hu, h]
    exact map_zero (matrixEquiv 1 one_ne_zero)
  obtain ⟨a, b, ha, _, h⟩ := (mem_quadric_iff_segre one_ne_zero u).mp ⟨hv, hne⟩
  obtain ⟨p, c, _, rfl⟩ := exists_smul_representative ha
  exact ⟨p, c • b, by rw [← hu, h, smul_vecMulVec, vecMulVec_smul]⟩

/-- Every projective point of the cone comes from at least one Segre point. -/
theorem cone_surjective {v : Space} (hv : v ∈ quadric 0) (hne : v ≠ 0) :
    ∃ p q : Point, ∃ c : ℂ, c ≠ 0 ∧ v = c • cone p q := by
  have hd : (matrix 0 v).det = 0 :=
    (mem_quadric_iff_det 0 v).mp (by simpa only [zero_pow two_ne_zero] using hv)
  obtain ⟨p, hp⟩ := exists_first _ hd
  have hf : HasFirst p (expand p v) := hp.add ((hasFirst_projection p).smul _)
  have hn : expand p v ≠ 0 := by
    intro h
    apply hne
    rw [← contract_expand p v, h]
    simp [contract, traceless]
  obtain ⟨q, c, hc, he⟩ := hf.eq_smul_segre hn
  exact ⟨p, q, c, hc, by rw [cone, ← contract_smul, ← he, contract_expand]⟩

end HodgeConjecture.QuadricContraction

end
