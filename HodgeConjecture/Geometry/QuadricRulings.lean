module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Algebra.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Lines on the family of quadrics x² + y² + z² = t w²

We represent a projective line by its two-dimensional vector subspace.
The fixed point `P = [0 : I : 1 : 0]` gives a way of selecting a line from
each ruling. The tangent plane at P cuts out precisely the two lines
indexed by the square roots of t. We follow them around the puncture.
-/

set_option autoImplicit false

namespace HodgeConjecture.QuadricRulings

noncomputable section

open Complex

/-- Homogeneous coordinates `((x, y), (z, w))`. -/
abbrev Space := (ℂ × ℂ) × (ℂ × ℂ)

/-- The affine cone of the projective fiber over t. -/
def quadric (t : ℂ) : Set Space :=
  {v | v.1.1 ^ 2 + v.1.2 ^ 2 + v.2.1 ^ 2 = t * v.2.2 ^ 2}

/-- A representative for the common point at infinity. -/
def P : Space := ((0, I), (1, 0))

theorem P_ne_zero : P ≠ 0 := by simp [P]

/-- The line with equations x = s w and y = I z. -/
def line (s : ℂ) : Submodule ℂ Space where
  carrier := {v | v.1.1 = s * v.2.2 ∧ v.1.2 = I * v.2.1}
  zero_mem' := by simp
  add_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    simp [hu, hu', hv, hv', mul_add]
  smul_mem' := by
    rintro a v ⟨hv, hv'⟩
    change a * v.1.1 = s * (a * v.2.2) ∧ a * v.1.2 = I * (a * v.2.1)
    rw [hv, hv']
    exact ⟨mul_left_comm _ _ _, mul_left_comm _ _ _⟩

theorem mem_line (s : ℂ) (v : Space) :
    v ∈ line s ↔ v.1.1 = s * v.2.2 ∧ v.1.2 = I * v.2.1 := Iff.rfl

theorem P_mem_line (s : ℂ) : P ∈ line s := by simp [P, mem_line]

/-- The free coordinates z and w on the line. -/
def lineEquiv (s : ℂ) : (ℂ × ℂ) ≃ₗ[ℂ] line s where
  toFun u := ⟨((s * u.2, I * u.1), u), rfl, rfl⟩
  invFun v := v.val.2
  left_inv _ := rfl
  right_inv v := by
    obtain ⟨hx, hy⟩ := (mem_line s v.val).mp v.property
    exact Subtype.ext (Prod.ext (Prod.ext hx.symm hy.symm) rfl)
  map_add' _ _ := by apply Subtype.ext; simp [mul_add]
  map_smul' a u := by
    apply Subtype.ext
    simp [mul_left_comm a]

theorem line_finrank (s : ℂ) : Module.finrank ℂ (line s) = 2 := by
  rw [← (lineEquiv s).finrank_eq, Module.finrank_prod, Module.finrank_self]

theorem line_subset_quadric (s : ℂ) : (line s : Set Space) ⊆ quadric (s ^ 2) := by
  rintro v ⟨hx, hy⟩
  change v.1.1 ^ 2 + v.1.2 ^ 2 + v.2.1 ^ 2 = s ^ 2 * v.2.2 ^ 2
  rw [hx, hy, mul_pow, mul_pow, I_sq]
  ring

theorem line_injective : Function.Injective line := by
  intro s t h
  have hv : ((s, 0), (0, 1)) ∈ line s := by simp [mem_line]
  rw [h] at hv
  simpa [mem_line] using hv

theorem line_eq_neg_iff (s : ℂ) : line s = line (-s) ↔ s = 0 := by
  rw [line_injective.eq_iff, eq_comm, CharZero.neg_eq_self_iff]

/-- At a nonzero parameter the two projective lines meet exactly at P. -/
theorem line_inf_neg {s : ℂ} (hs : s ≠ 0) :
    line s ⊓ line (-s) = Submodule.span ℂ {P} := by
  apply le_antisymm
  · rintro ⟨⟨x, y⟩, z, w⟩ ⟨⟨hx, hy⟩, hx', _⟩
    change x = s * w at hx
    change x = -s * w at hx'
    have hw : w = 0 := by
      have he : s * w = -(s * w) := by rw [← neg_mul, ← hx', ← hx]
      exact (mul_eq_zero.mp (CharZero.neg_eq_self_iff.mp he.symm)).resolve_left hs
    apply Submodule.mem_span_singleton.mpr
    refine ⟨z, ?_⟩
    change y = I * z at hy
    simp [P, hx, hy, hw, mul_comm z I]
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨P_mem_line _, P_mem_line _⟩)

/-- If v and v + P are on the quadric, then v lies in its tangent plane at P. -/
theorem tangent {t : ℂ} {v : Space} (h : v ∈ quadric t) (h' : v + P ∈ quadric t) :
    v.1.2 = I * v.2.1 := by
  simp [P, quadric] at h h'
  apply mul_left_cancel₀ (show 2 * I ≠ 0 by simp)
  linear_combination h' - h - (1 + 2 * v.2.1) * Complex.I_sq

/-- The tangent plane section factors over the square-root cover. -/
theorem tangent_section (s : ℂ) (v : Space) :
    v ∈ quadric (s ^ 2) ∧ v.1.2 = I * v.2.1 ↔ v ∈ line s ∨ v ∈ line (-s) := by
  constructor
  · rintro ⟨h, hy⟩
    have hx : v.1.1 ^ 2 = (s * v.2.2) ^ 2 := by
      change v.1.1 ^ 2 + v.1.2 ^ 2 + v.2.1 ^ 2 = s ^ 2 * v.2.2 ^ 2 at h
      rw [hy, mul_pow, I_sq] at h
      rw [mul_pow]
      linear_combination h
    simpa [mem_line, hy, neg_mul] using sq_eq_sq_iff_eq_or_eq_neg.mp hx
  · rintro (h | h)
    · exact ⟨line_subset_quadric s h, ((mem_line _ _).mp h).2⟩
    · exact ⟨by simpa only [neg_sq] using line_subset_quadric (-s) h, ((mem_line _ _).mp h).2⟩

/-- All projective lines on the fiber through P, including the singular fiber. -/
theorem lines_through_P (s : ℂ) (L : Submodule ℂ Space) :
    Module.finrank ℂ L = 2 ∧ P ∈ L ∧ (L : Set Space) ⊆ quadric (s ^ 2) ↔
      L = line s ∨ L = line (-s) := by
  constructor
  · rintro ⟨hd, hp, hq⟩
    have cover (v : Space) (hv : v ∈ L) : v ∈ line s ∨ v ∈ line (-s) :=
      (tangent_section s v).mp ⟨hq hv, tangent (hq hv) (hq (L.add_mem hv hp))⟩
    by_cases h : L ≤ line s
    · exact Or.inl (Submodule.eq_of_le_of_finrank_eq h (hd.trans (line_finrank s).symm))
    obtain ⟨u, hu, hu'⟩ := Set.not_subset.mp h
    right
    apply Submodule.eq_of_le_of_finrank_eq _ (hd.trans (line_finrank (-s)).symm)
    intro v hv
    rcases cover v hv with hv' | hv'
    · rcases cover (u + v) (L.add_mem hu hv) with ha | ha
      · exact (hu' (by simpa using (line s).sub_mem ha hv')).elim
      · simpa using (line (-s)).sub_mem ha ((cover u hu).resolve_left hu')
    · exact hv'
  · rintro (rfl | rfl)
    · exact ⟨line_finrank _, P_mem_line _, line_subset_quadric _⟩
    · exact ⟨line_finrank _, P_mem_line _, by simpa only [neg_sq] using line_subset_quadric (-s)⟩

/-- Segre matrix for the choice of square root s. -/
def matrix (s : ℂ) (v : Space) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![s * v.2.2 + v.2.1, v.1.1 - I * v.1.2; v.1.1 + I * v.1.2, s * v.2.2 - v.2.1]

/-- Away from zero the matrix entries are a linear change of homogeneous coordinates. -/
def matrixEquiv (s : ℂ) (hs : s ≠ 0) : Space ≃ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun := matrix s
  invFun m := (((m 0 1 + m 1 0) / 2, I * (m 0 1 - m 1 0) / 2),
    ((m 0 0 - m 1 1) / 2, (m 0 0 + m 1 1) / (2 * s)))
  left_inv v := by
    obtain ⟨⟨x, y⟩, z, w⟩ := v
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> dsimp [matrix]
    · ring
    · linear_combination -y * Complex.I_sq
    · ring
    · field_simp
      ring
  right_inv m := by
    rw [← Matrix.ext_iff]
    simp [matrix, Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · field_simp
      ring
    · linear_combination (m 1 0 - m 0 1) / 2 * Complex.I_sq
    · linear_combination (m 0 1 - m 1 0) / 2 * Complex.I_sq
    · field_simp
      ring
  map_add' u v := by
    rw [← Matrix.ext_iff]
    simp [matrix, Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring
  map_smul' a v := by
    rw [← Matrix.ext_iff]
    simp [matrix, Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

theorem mem_quadric_iff_det (s : ℂ) (v : Space) :
    v ∈ quadric (s ^ 2) ↔ (matrix s v).det = 0 := by
  simp only [quadric, Set.mem_ofPred_eq, matrix, Matrix.det_fin_two_of]
  constructor <;> intro h <;> linear_combination -h + v.1.2 ^ 2 * Complex.I_sq

private theorem vanishing_minors (m : Matrix (Fin 2) (Fin 2) ℂ) (h : m.det = 0)
    (i j k l : Fin 2) : m k l * m i j = m k j * m i l := by
  rw [Matrix.det_fin_two] at h
  revert i j k l
  simp only [Fin.forall_fin_two, true_and, and_true]
  repeat' apply And.intro
  all_goals first | ring1 | linear_combination h | linear_combination -h

/-- On a smooth fiber every nonzero homogeneous representative gives
a product of two nonzero vectors, and every such product lies on the fiber. -/
theorem mem_quadric_iff_segre {s : ℂ} (hs : s ≠ 0) (v : Space) :
    v ∈ quadric (s ^ 2) ∧ v ≠ 0 ↔
      ∃ a b : Fin 2 → ℂ, a ≠ 0 ∧ b ≠ 0 ∧ matrix s v = Matrix.vecMulVec a b := by
  rw [mem_quadric_iff_det]
  have hn : matrix s v ≠ 0 ↔ v ≠ 0 := (matrixEquiv s hs).map_ne_zero_iff
  constructor
  · rintro ⟨hd, hv⟩
    have h := hn.mpr hv
    rw [Ne, ← Matrix.ext_iff] at h
    obtain ⟨i, hi⟩ := not_forall.mp h
    obtain ⟨j, hj⟩ := not_forall.mp hi
    change matrix s v i j ≠ 0 at hj
    refine ⟨fun k => matrix s v k j, fun l => matrix s v i l / matrix s v i j,
      fun he => hj (congrFun he i), ?_, ?_⟩
    · intro he
      exact (div_ne_zero hj hj) (congrFun he j)
    · apply Matrix.ext
      intro k l
      rw [Matrix.vecMulVec_apply, ← mul_div_assoc, eq_div_iff hj]
      exact vanishing_minors _ hd i j k l
  · rintro ⟨a, b, ha, hb, he⟩
    rw [← hn, he]
    refine ⟨?_, Matrix.vecMulVec_ne_zero ha hb⟩
    simp only [Matrix.det_fin_two, Matrix.vecMulVec_apply]
    ring

/-- The first distinguished generator has fixed second Segre factor. -/
theorem line_iff_right_factor (s : ℂ) (v : Space) :
    v ∈ line s ↔ ∃ a : Fin 2 → ℂ, matrix s v = Matrix.vecMulVec a ![1, 1] := by
  rw [mem_line]
  constructor
  · rintro ⟨hx, hy⟩
    refine ⟨![s * v.2.2 + v.2.1, s * v.2.2 - v.2.1], ?_⟩
    rw [← Matrix.ext_iff]
    simp [matrix, Fin.forall_fin_two, Matrix.vecMulVec_apply, hx, hy, ← mul_assoc, sub_eq_add_neg]
  · rintro ⟨a, ha⟩
    rw [← Matrix.ext_iff] at ha
    simp [matrix, Fin.forall_fin_two, Matrix.vecMulVec_apply] at ha
    obtain ⟨⟨h₀, h₁⟩, h₂, h₃⟩ := ha
    constructor
    · linear_combination (h₁ + h₂ - h₀ - h₃) / 2
    · apply mul_left_cancel₀ (show 2 * I ≠ 0 by simp)
      linear_combination h₀ - h₁ + h₂ - h₃ - 2 * v.2.1 * Complex.I_sq

/-- The second distinguished generator has fixed first Segre factor. -/
theorem line_neg_iff_left_factor (s : ℂ) (v : Space) :
    v ∈ line (-s) ↔ ∃ b : Fin 2 → ℂ, matrix s v = Matrix.vecMulVec ![1, -1] b := by
  rw [mem_line]
  constructor
  · rintro ⟨hx, hy⟩
    refine ⟨![s * v.2.2 + v.2.1, -s * v.2.2 + v.2.1], ?_⟩
    rw [← Matrix.ext_iff]
    simp [matrix, Fin.forall_fin_two, Matrix.vecMulVec_apply, hx, hy, ← mul_assoc]
    constructor <;> ring
  · rintro ⟨b, hb⟩
    rw [← Matrix.ext_iff] at hb
    simp [matrix, Fin.forall_fin_two, Matrix.vecMulVec_apply] at hb
    obtain ⟨⟨h₀, h₁⟩, h₂, h₃⟩ := hb
    constructor
    · linear_combination (h₀ + h₁ + h₂ + h₃) / 2
    · apply mul_left_cancel₀ (show 2 * I ≠ 0 by simp)
      linear_combination h₀ - h₁ + h₂ - h₃ - 2 * v.2.1 * Complex.I_sq

/-- Changing the square root exchanges the two factors on the entire Segre cone. -/
theorem segre_exchange (s : ℂ) (v : Space) {a b : Fin 2 → ℂ}
    (h : matrix s v = Matrix.vecMulVec a b) :
    matrix (-s) v = Matrix.vecMulVec ![b 1, -b 0] ![-a 1, a 0] := by
  rw [← Matrix.ext_iff] at h ⊢
  simp [matrix, Fin.forall_fin_two, Matrix.vecMulVec_apply] at h ⊢
  obtain ⟨⟨h₀, h₁⟩, h₂, h₃⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · linear_combination -h₃
  · linear_combination h₁
  · linear_combination h₂
  · linear_combination -h₀

/-- The upper semicircle lifting one positive turn. -/
def lift (u : ℝ) : ℂ := Complex.exp (u * Real.pi * I)

/-- A positively oriented circle in the punctured parameter plane. -/
def loop (u : ℝ) : ℂ := Complex.exp (2 * u * Real.pi * I)

theorem continuous_lift : Continuous lift := by unfold lift; fun_prop

theorem continuous_loop : Continuous loop := by unfold loop; fun_prop

theorem lift_sq (u : ℝ) : lift u ^ 2 = loop u := by
  unfold lift loop
  rw [sq, ← Complex.exp_add]
  congr 1
  ring

theorem lift_ne_zero (u : ℝ) : lift u ≠ 0 := Complex.exp_ne_zero _

theorem loop_ne_zero (u : ℝ) : loop u ≠ 0 := Complex.exp_ne_zero _

@[simp] theorem lift_zero : lift 0 = 1 := by simp [lift]

@[simp] theorem lift_one : lift 1 = -1 := by simp [lift, Complex.exp_pi_mul_I]

@[simp] theorem loop_zero : loop 0 = 1 := by simp [← lift_sq]

@[simp] theorem loop_one : loop 1 = 1 := by simp [← lift_sq]

/-- Every continuous square root along one positive turn ends at its negative,
regardless of its initial sign. -/
theorem lift_endpoint {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hsq : ∀ u ∈ Set.Icc (0 : ℝ) 1, f u ^ 2 = loop u) : f 1 = -f 0 := by
  have h : Set.EqOn (f ^ 2) (lift ^ 2) (Set.Icc 0 1) :=
    fun u hu => (hsq u hu).trans (lift_sq u).symm
  rcases isPreconnected_Icc.eq_or_eq_neg_of_sq_eq hf continuous_lift.continuousOn h
      (fun _ => lift_ne_zero _) with he | he <;>
    rw [he (Set.left_mem_Icc.mpr zero_le_one), he (Set.right_mem_Icc.mpr zero_le_one)] <;>
    simp

/-- A continuous choice of square root carries the initial generator to the
other generator on the same quadric. -/
theorem line_monodromy {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hsq : ∀ u ∈ Set.Icc (0 : ℝ) 1, f u ^ 2 = loop u) :
    line (f 1) = line (-f 0) ∧ line (f 0) ≠ line (f 1) := by
  have hn : f 0 ≠ 0 := by
    intro h
    simpa [h] using hsq 0 (Set.left_mem_Icc.mpr zero_le_one)
  simp [lift_endpoint hf hsq, line_eq_neg_iff, hn]

/-- The two choices exchange after one turn. -/
theorem lift_add_one (u : ℝ) : lift (u + 1) = -lift u := by
  simp [lift, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]

theorem line_exchange (u : ℝ) :
    line (lift (u + 1)) = line (-lift u) ∧ line (-lift (u + 1)) = line (lift u) ∧
      line (lift u) ≠ line (-lift u) := by
  simp [lift_add_one, line_eq_neg_iff, lift_ne_zero]

end

end HodgeConjecture.QuadricRulings
