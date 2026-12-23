module

public import HodgeConjecture.Realization.Betti.ProjectiveLineConjugation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The real vanishing sphere of the quadric pencil

Use homogeneous coordinates `[1:a]` on the finite chart. The Segre image of
the conjugation graph is a rank-one Hermitian matrix. Normalizing its trace
and reading off its three traceless coordinates gives stereographic coordinates
on the real unit sphere. Scaling by `s` gives the real sphere in the affine
patch `w = 1` of `x² + y² + z² = s² w²`, including its collapse at `s = 0`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.QuadricVanishingSphere

open ProjectiveLineComplexPoints
open ProjectiveLineConjugation (pointMap pointMap_finite pointMap_infinity)

abbrev Triple := ℝ × ℝ × ℝ

/-- The real sphere in the affine fiber at parameter `t = s²`. -/
def sphere (s : ℝ) : Set Triple := {u | u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 = s ^ 2}

private theorem denom_ne (a : ℂ) : 1 + Complex.normSq a ≠ 0 :=
  (add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg a)).ne'

/-- Stereographic parametrization with the south pole at infinity. -/
def direction (p : Point) : Triple :=
  Option.elim' (0, 0, -1) (fun a : ℂ ↦
    (2 * a.re / (1 + Complex.normSq a), 2 * a.im / (1 + Complex.normSq a),
      (1 - Complex.normSq a) / (1 + Complex.normSq a))) (onePointHomeomorph p)

@[simp] theorem direction_finite (a : ℂ) :
    direction (finite a) =
      (2 * a.re / (1 + Complex.normSq a), 2 * a.im / (1 + Complex.normSq a),
        (1 - Complex.normSq a) / (1 + Complex.normSq a)) := by
  rw [direction, onePointHomeomorph_finite]
  rfl

@[simp] theorem direction_infinity : direction infinity = (0, 0, -1) := by
  rw [direction, onePointHomeomorph_infinity]
  rfl

theorem direction_reciprocal (a : ℂ) :
    direction (reciprocal a) =
      (2 * a.re / (1 + Complex.normSq a), 2 * -a.im / (1 + Complex.normSq a),
        (Complex.normSq a - 1) / (1 + Complex.normSq a)) := by
  by_cases ha : a = 0
  · subst a
    rw [show reciprocal 0 = infinity from rfl, direction_infinity]
    simp
  have h := (Complex.normSq_pos.mpr ha).ne'
  have hd := denom_ne a
  have hi := denom_ne a⁻¹
  rw [Complex.normSq_inv] at hi
  rw [reciprocal_eq_finite_inv a ha, direction_finite, Complex.inv_re, Complex.inv_im,
    Complex.normSq_inv]
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> apply (div_eq_div_iff hi hd).mpr <;> field_simp <;> ring

theorem continuous_direction : Continuous direction := by
  have hd : Continuous (fun a : ℂ ↦ 1 + Complex.normSq a) :=
    continuous_const.add Complex.continuous_normSq
  have hx := ((continuous_const (y := (2 : ℝ))).mul Complex.continuous_re).div₀ hd denom_ne
  have hf : Continuous (direction ∘ finite) := by
    simp only [Function.comp_def, direction_finite]
    exact hx.prodMk (((continuous_const.mul Complex.continuous_im).div₀ hd denom_ne).prodMk
      ((continuous_const.sub Complex.continuous_normSq).div₀ hd denom_ne))
  have hr : Continuous (direction ∘ reciprocal) := by
    simp only [Function.comp_def, direction_reciprocal]
    exact hx.prodMk (((continuous_const.mul Complex.continuous_im.neg).div₀ hd denom_ne).prodMk
      ((Complex.continuous_normSq.sub continuous_const).div₀ hd denom_ne))
  rw [continuous_iff_charts]
  constructor
  · convert hf.comp (AffineLineComplexPoints.continuous_evaluation Polynomial.X) using 1
    funext a
    exact congrArg (direction ∘ xChart) (AffineLineComplexPoints.evalPoint_coordinate a).symm
  · convert hr.comp (AffineLineComplexPoints.continuous_evaluation Polynomial.X) using 1
    funext a
    exact congrArg (direction ∘ yChart) (AffineLineComplexPoints.evalPoint_coordinate a).symm

theorem direction_mem (p : Point) : direction p ∈ sphere 1 := by
  rcases finite_or_infinity p with ⟨a, rfl⟩ | rfl
  · have hd := denom_ne a
    simp only [sphere, Set.mem_ofPred_eq, direction_finite]
    field_simp
    rw [Complex.normSq_apply]
    ring
  · simp [sphere]

/-- Projection from the south pole, extended at the pole itself. -/
def stereographic (u : Triple) : Point :=
  if 1 + u.2.2 = 0 then infinity else finite ⟨u.1 / (1 + u.2.2), u.2.1 / (1 + u.2.2)⟩

@[simp] theorem stereographic_direction (p : Point) : stereographic (direction p) = p := by
  rcases finite_or_infinity p with ⟨a, rfl⟩ | rfl
  · have hd := denom_ne a
    have h : 1 + (1 - Complex.normSq a) / (1 + Complex.normSq a) =
        2 / (1 + Complex.normSq a) := by field_simp; ring
    simp only [stereographic, direction_finite, h, ite_eq_right (div_ne_zero two_ne_zero hd)]
    apply congrArg finite
    apply Complex.ext <;> dsimp <;> field_simp
  · simp [stereographic]

theorem direction_stereographic {u : Triple} (hu : u ∈ sphere 1) :
    direction (stereographic u) = u := by
  obtain ⟨x, y, z⟩ := u
  change x ^ 2 + y ^ 2 + z ^ 2 = 1 ^ 2 at hu
  simp only [stereographic]
  split
  next hz =>
    have h : z = -1 := by linarith
    subst z
    have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    simp [hx, hy]
  next hz =>
    have hn : Complex.normSq ⟨x / (1 + z), y / (1 + z)⟩ = (1 - z) / (1 + z) := by
      rw [Complex.normSq_mk]
      field_simp
      linarith
    have hd : 1 + (1 - z) / (1 + z) = 2 / (1 + z) := by field_simp; ring
    simp only [direction_finite, hn, hd, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
    ring

/-- The family of real points, with the square root of the parameter as scale. -/
def vanishing (s : ℝ) (p : Point) : Triple := s • direction p

theorem continuous_vanishing : Continuous (fun q : ℝ × Point ↦ vanishing q.1 q.2) :=
  continuous_fst.smul (continuous_direction.comp continuous_snd)

@[simp] theorem vanishing_zero (p : Point) : vanishing 0 p = 0 := zero_smul ℝ _

theorem vanishing_mem (s : ℝ) (p : Point) : vanishing s p ∈ sphere s := by
  have h := direction_mem p
  simp only [sphere, Set.mem_ofPred_eq, vanishing, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h ⊢
  linear_combination s ^ 2 * h

theorem vanishing_injective {s : ℝ} (hs : s ≠ 0) : Function.Injective (vanishing s) := by
  intro p q hpq
  have h : direction p = direction q := smul_right_injective _ hs hpq
  simpa only [stereographic_direction] using congrArg stereographic h

theorem range_vanishing {s : ℝ} (hs : s ≠ 0) : Set.range (vanishing s) = sphere s := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr (vanishing_mem s)) ?_
  intro u hu
  have h : s⁻¹ • u ∈ sphere 1 := by
    simp only [sphere, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow] at hu ⊢
    rw [← mul_add, ← mul_add, hu, ← mul_pow, inv_mul_cancel₀ hs]
  exact ⟨stereographic (s⁻¹ • u), by rw [vanishing, direction_stereographic h, smul_inv_smul₀ hs]⟩

/-- Every nonzero slice identifies the projective line with the entire real sphere. -/
def sphereHomeomorph (s : ℝ) (hs : s ≠ 0) : Point ≃ₜ sphere s :=
  let f : Point → sphere s := fun p ↦ ⟨vanishing s p, vanishing_mem s p⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ h ↦ vanishing_injective hs (congrArg Subtype.val h)
    · intro u
      obtain ⟨p, hp⟩ := show u.val ∈ Set.range (vanishing s) by rw [range_vanishing hs]; exact u.prop
      exact ⟨p, Subtype.ext hp⟩
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    (show Continuous f from (show Continuous (vanishing s) from
      (continuous_const (y := s)).smul continuous_direction).subtype_mk (vanishing_mem s))

@[simp] theorem sphereHomeomorph_apply (s : ℝ) (hs : s ≠ 0) (p : Point) :
    (sphereHomeomorph s hs p).val = vanishing s p := rfl

/-- Complex homogeneous coordinates of the family in the patch `w = 1`. -/
def patch (s : ℝ) (p : Point) : (ℂ × ℂ) × (ℂ × ℂ) :=
  (((vanishing s p).1, (vanishing s p).2.1), ((vanishing s p).2.2, 1))

@[simp] theorem patch_zero (p : Point) : patch 0 p = ((0, 0), (0, 1)) := by simp [patch]

theorem continuous_patch : Continuous (fun q : ℝ × Point ↦ patch q.1 q.2) :=
  ((Complex.continuous_ofReal.comp continuous_vanishing.fst).prodMk
    (Complex.continuous_ofReal.comp continuous_vanishing.snd.fst)).prodMk
  ((Complex.continuous_ofReal.comp continuous_vanishing.snd.snd).prodMk continuous_const)

theorem vanishing_quadric (s : ℝ) (p : Point) :
    (patch s p).1.1 ^ 2 + (patch s p).1.2 ^ 2 + (patch s p).2.1 ^ 2 =
      (s : ℂ) ^ 2 * (patch s p).2.2 ^ 2 := by
  have h := congrArg Complex.ofReal (show (vanishing s p).1 ^ 2 + (vanishing s p).2.1 ^ 2 +
    (vanishing s p).2.2 ^ 2 = s ^ 2 from vanishing_mem s p)
  simpa [patch] using h

open Matrix

/-- Standard homogeneous representatives for the finite points and infinity. -/
def representative (p : Point) : Fin 2 → ℂ :=
  Option.elim' ![0, 1] (fun a : ℂ ↦ ![1, a]) (onePointHomeomorph p)

@[simp] theorem representative_finite (a : ℂ) : representative (finite a) = ![1, a] := by
  rw [representative, onePointHomeomorph_finite]
  rfl

@[simp] theorem representative_infinity : representative infinity = ![0, 1] := by
  rw [representative, onePointHomeomorph_infinity]
  rfl

theorem representative_conj (p : Point) :
    representative (pointMap p) = star (representative p) := by
  rcases finite_or_infinity p with ⟨a, rfl⟩ | rfl
  · rw [pointMap_finite]
    funext i
    fin_cases i <;> simp
  · rw [pointMap_infinity]
    funext i
    fin_cases i <;> simp

theorem representative_has_one (p : Point) : ∃ i, representative p i = 1 := by
  rcases finite_or_infinity p with ⟨a, rfl⟩ | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

theorem representative_ne_zero (p : Point) : representative p ≠ 0 := by
  obtain ⟨i, hi⟩ := representative_has_one p
  exact fun h ↦ one_ne_zero (hi.symm.trans (congrFun h i))

theorem exists_smul_representative {a : Fin 2 → ℂ} (ha : a ≠ 0) :
    ∃ p : Point, ∃ c : ℂ, c ≠ 0 ∧ a = c • representative p := by
  by_cases ha₀ : a 0 = 0
  · have ha₁ : a 1 ≠ 0 := by
      intro h
      apply ha
      funext i
      fin_cases i <;> simp [ha₀, h]
    refine ⟨infinity, a 1, ha₁, ?_⟩
    funext i
    fin_cases i <;> simp [ha₀]
  · refine ⟨finite (a 1 / a 0), a 0, ha₀, ?_⟩
    funext i
    fin_cases i <;> simp
    field_simp

theorem representative_unique {p q : Point} {c : ℂ}
    (h : representative p = c • representative q) : p = q := by
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  rcases finite_or_infinity p with ⟨a, rfl⟩ | rfl <;>
    rcases finite_or_infinity q with ⟨b, rfl⟩ | rfl <;> simp at h₀ h₁ ⊢
  · subst c
    rw [one_mul] at h₁
    rw [h₁]
  · subst c
    simp at h₁

/-- Segre matrix of the two points, before normalizing the homogeneous coordinates. -/
def segre (p q : Point) : Matrix (Fin 2) (Fin 2) ℂ :=
  vecMulVec (representative p) (representative q)

theorem segre_ne_zero (p q : Point) : segre p q ≠ 0 :=
  vecMulVec_ne_zero (representative_ne_zero p) (representative_ne_zero q)

/-- Every nonzero outer product has a representative in the two projective charts. -/
theorem exists_smul_segre {a b : Fin 2 → ℂ} (h : vecMulVec a b ≠ 0) :
    ∃ p q : Point, ∃ c : ℂ, c ≠ 0 ∧ vecMulVec a b = c • segre p q := by
  rw [Ne, vecMulVec_eq_zero, not_or] at h
  obtain ⟨p, c, hc, rfl⟩ := exists_smul_representative h.1
  obtain ⟨q, d, hd, rfl⟩ := exists_smul_representative h.2
  exact ⟨p, q, c * d, mul_ne_zero hc hd, by rw [smul_vecMulVec, vecMulVec_smul, smul_smul, segre]⟩

/-- A nonzero row and a nonzero column recover both projective coordinates. -/
theorem segre_unique {p q r s : Point} {c : ℂ} (h : segre p q = c • segre r s) :
    p = r ∧ q = s := by
  obtain ⟨i, hi⟩ := representative_has_one p
  obtain ⟨j, hj⟩ := representative_has_one q
  constructor
  · apply representative_unique (c := c * representative s j)
    funext k
    have hk := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M k j) h
    simp only [segre, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, hj, mul_one] at hk
    rw [hk, Pi.smul_apply, smul_eq_mul]
    ring
  · apply representative_unique (c := c * representative r i)
    funext k
    have hk := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i k) h
    simp only [segre, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, hi, one_mul] at hk
    rw [hk, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem smul_segre_unique {p q r s : Point} {c d : ℂ} (hc : c ≠ 0)
    (h : c • segre p q = d • segre r s) : p = r ∧ q = s := by
  apply segre_unique (c := c⁻¹ * d)
  rw [← smul_smul, ← h, inv_smul_smul₀ hc]

theorem trace_segre_finite (a : ℂ) :
    (segre (finite a) (pointMap (finite a))).trace = 1 + (Complex.normSq a : ℂ) := by
  rw [pointMap_finite, segre, trace_vecMulVec]
  simp [dotProduct, Fin.sum_univ_two, Complex.mul_conj]

theorem trace_segre_infinity : (segre infinity (pointMap infinity)).trace = 1 := by
  rw [pointMap_infinity, segre, trace_vecMulVec]
  simp [dotProduct, Fin.sum_univ_two]

theorem trace_segre_ne (p : Point) : (segre p (pointMap p)).trace ≠ 0 := by
  rcases finite_or_infinity p with ⟨a, rfl⟩ | rfl
  · rw [trace_segre_finite, ← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (denom_ne a)
  · rw [trace_segre_infinity]; exact one_ne_zero

/-- The trace-one representative of the Segre image of the conjugation graph. -/
def projection (p : Point) : Matrix (Fin 2) (Fin 2) ℂ :=
  (segre p (pointMap p)).trace⁻¹ • segre p (pointMap p)

@[simp] theorem trace_projection (p : Point) : (projection p).trace = 1 := by
  rw [projection, trace_smul, smul_eq_mul, inv_mul_cancel₀ (trace_segre_ne p)]

theorem projection_idempotent (p : Point) : projection p * projection p = projection p := by
  have h : (representative (pointMap p)) ⬝ᵥ (representative p) = (segre p (pointMap p)).trace :=
    (dotProduct_comm _ _).trans (trace_vecMulVec _ _).symm
  rw [projection, Matrix.smul_mul, Matrix.mul_smul]
  have he : segre p (pointMap p) * segre p (pointMap p) =
      (segre p (pointMap p)).trace • segre p (pointMap p) := by
    unfold segre
    rw [vecMulVec_mul_vecMulVec, h, vecMulVec_smul]
    rfl
  rw [he, inv_smul_smul₀ (trace_segre_ne p)]

theorem projection_rank (p : Point) : (projection p).rank = 1 := by
  apply le_antisymm
  · rw [projection, segre, ← vecMulVec_smul]
    exact rank_vecMulVec_le _ _
  · rw [Matrix.rank, Submodule.one_le_finrank_iff, Ne, LinearMap.range_eq_bot]
    intro h
    have hz : projection p = 0 := Matrix.toLin'.injective (h.trans (map_zero _).symm)
    have ht := trace_projection p
    rw [hz, trace_zero] at ht
    exact zero_ne_one ht

theorem projection_hermitian (p : Point) : (projection p).IsHermitian := by
  apply Matrix.IsHermitian.smul
  · rw [segre, representative_conj]
    ext i j
    simp [Matrix.conjTranspose_apply, vecMulVec_apply, mul_comm]
  · rcases finite_or_infinity p with ⟨a, rfl⟩ | rfl
    · rw [trace_segre_finite]
      simp [IsSelfAdjoint]
    · rw [trace_segre_infinity]
      simp [IsSelfAdjoint]

/-- The determinantal form of the quadric equation for the real patch. -/
def pencilMatrix (s : ℝ) (u : Triple) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(s : ℂ) + u.2.2, (u.1 : ℂ) - u.2.1 * Complex.I;
     (u.1 : ℂ) + u.2.1 * Complex.I, (s : ℂ) - u.2.2]

/-- The shrinking sphere is obtained from the same conjugation graph used for
the signed ruling test. The equality holds at zero as well. -/
theorem pencilMatrix_vanishing (s : ℝ) (p : Point) :
    pencilMatrix s (vanishing s p) = (2 * (s : ℂ)) • projection p := by
  rcases finite_or_infinity p with ⟨a, rfl⟩ | rfl
  · have hd := trace_segre_ne (finite a)
    rw [trace_segre_finite] at hd
    rw [projection, trace_segre_finite, pointMap_finite]
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [pencilMatrix, vanishing, segre, Complex.mul_conj,
        Complex.re_eq_add_conj, Complex.im_eq_sub_conj] <;> field_simp <;> ring
  · rw [projection, trace_segre_infinity, pointMap_infinity]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [pencilMatrix, vanishing, segre]
    ring

/-- Normalization cancels the discontinuity of the chosen homogeneous representatives. -/
theorem continuous_projection : Continuous projection := by
  have he : projection = fun p ↦ (2 : ℂ)⁻¹ • pencilMatrix 1 (direction p) := by
    funext p
    have h := pencilMatrix_vanishing 1 p
    simp only [vanishing, one_smul, Complex.ofReal_one, mul_one] at h
    rw [h, inv_smul_smul₀ two_ne_zero]
  rw [he]
  refine Continuous.const_smul (g := fun p ↦ pencilMatrix 1 (direction p)) ?_ (2 : ℂ)⁻¹
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [pencilMatrix]
  · exact continuous_const.add (Complex.continuous_ofReal.comp continuous_direction.snd.snd)
  · exact (Complex.continuous_ofReal.comp continuous_direction.fst).sub
      ((Complex.continuous_ofReal.comp continuous_direction.snd.fst).mul continuous_const)
  · exact (Complex.continuous_ofReal.comp continuous_direction.fst).add
      ((Complex.continuous_ofReal.comp continuous_direction.snd.fst).mul continuous_const)
  · exact continuous_const.sub (Complex.continuous_ofReal.comp continuous_direction.snd.snd)

end HodgeConjecture.QuadricVanishingSphere

end
