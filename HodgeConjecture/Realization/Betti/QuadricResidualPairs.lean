module

public import HodgeConjecture.Realization.Betti.QuadricComparison
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-!
# The full space of residual two-sheet correspondences

Intersection with the unequal-pair cycle projects onto a plane in the
rational split Chow group. Actual pullback by reversal of ordered pairs
splits that plane into two lines. Half-sum and half-difference read the
coefficients of the transposition and the oriented difference respectively.
The conjugation graph tests probe exactly the latter line.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.QuadricResidualPairs

open SplitZeroCycles SplitChowCorrespondence QuadricCollision QuadricComparison
open ProjectiveLineProductBetti ProjectiveLineProductGraph
open ProjectiveLineConjugation (pointMap)

/-- The complement of intersection with the diagonal. -/
def residual : Module.End ℚ Pairs := 1 - diagonalProjector

theorem residual_apply (x : Pairs) : residual x = x - select x := rfl

theorem residual_entries (x : Pairs) (i j : Bool) :
    matrixAlgEquiv ℂ Bool (residual x) j i =
      if i = j then 0 else matrixAlgEquiv ℂ Bool x j i := by
  rw [residual_apply, map_sub, Matrix.sub_apply, select_entries]
  split <;> simp

theorem off_intersection_eq (x : Pairs) :
    chowIntersection ℂ ℚ (off : Correspondence ℂ Bool Bool) x = residual x := by
  apply (matrixAlgEquiv ℂ Bool).injective
  ext j i
  rw [residual_entries]
  change chowCoordinates ℂ _ ℚ (chowIntersection ℂ ℚ _ _) (i,j) = _
  erw [chowCoordinates_intersection]
  change matrixAlgEquiv ℂ Bool off j i * matrixAlgEquiv ℂ Bool x j i = _
  rw [off_entries]
  split <;> simp

theorem residual_idempotent : IsIdempotentElem residual :=
  diagonalProjector_idempotent.one_sub

theorem range_residual_eq_ker :
    LinearMap.range residual = LinearMap.ker diagonalProjector :=
  (LinearMap.IsIdempotentElem.ker_eq_range_one_sub diagonalProjector_idempotent).symm

/-- The ordered point (false,true) minus the point (true,false). -/
def alt : Pairs :=
  (pointCorrespondence ℂ false true : Pairs) - (pointCorrespondence ℂ true false : Pairs)

theorem alt_entries (i j : Bool) :
    matrixAlgEquiv ℂ Bool alt j i = if i = j then 0 else if i then -1 else 1 := by
  rw [alt, map_sub]
  simp only [matrixAlgEquiv_apply, matrixCoordinates_pointCorrespondence]
  cases i <;> cases j <;> simp [Matrix.single]

/-- Convolution, with the chosen ordering of the two sheets. -/
theorem alt_square : alt * alt = -1 := by
  apply (matrixAlgEquiv ℂ Bool).injective
  rw [map_mul, map_neg, map_one]
  ext j i
  rw [Matrix.mul_apply]
  cases i <;> cases j <;> simp [alt_entries, -matrixAlgEquiv_apply]

/-- Intersecting the signed class with itself instead recovers the full residual support. -/
theorem alt_intersection :
    chowIntersection ℂ ℚ (alt : Correspondence ℂ Bool Bool) alt = off := by
  apply (matrixAlgEquiv ℂ Bool).injective
  ext j i
  change chowCoordinates ℂ _ ℚ (chowIntersection ℂ ℚ _ _) (i,j) = _
  erw [chowCoordinates_intersection]
  change matrixAlgEquiv ℂ Bool alt j i * matrixAlgEquiv ℂ Bool alt j i = _
  rw [alt_entries, off_entries]
  split_ifs <;> simp

theorem residual_off : residual off = off := by rw [residual_apply, select_off, sub_zero]

theorem residual_alt : residual alt = alt := by
  apply (matrixAlgEquiv ℂ Bool).injective
  ext j i
  rw [residual_entries, alt_entries]
  split <;> rfl

/-- Read symmetric and alternating coefficients without using any ambient classes. -/
def weights : Pairs →ₗ[ℚ] ℚ × ℚ where
  toFun x :=
    let M := matrixAlgEquiv ℂ Bool x
    ((M true false + M false true) / 2, (M true false - M false true) / 2)
  map_add' x y := by
    apply Prod.ext <;> simp only [map_add, Matrix.add_apply, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' r x := by
    apply Prod.ext <;> simp only [map_smul, Matrix.smul_apply, RingHom.id_apply, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] <;> ring

theorem weights_apply (x : Pairs) :
    weights x = ((matrixAlgEquiv ℂ Bool x true false + matrixAlgEquiv ℂ Bool x false true) / 2,
      (matrixAlgEquiv ℂ Bool x true false - matrixAlgEquiv ℂ Bool x false true) / 2) := rfl

theorem weights_off : weights off = (1,0) := by
  rw [weights_apply, off_entries, off_entries]
  norm_num

theorem weights_alt : weights alt = (0,1) := by
  rw [weights_apply, alt_entries, alt_entries]
  norm_num

theorem off_ne_zero : off ≠ 0 := by
  intro h
  have e := weights_off
  rw [h, map_zero] at e
  exact zero_ne_one (congrArg Prod.fst e)

theorem alt_ne_zero : alt ≠ 0 := by
  intro h
  have e := weights_alt
  rw [h, map_zero] at e
  exact zero_ne_one (congrArg Prod.snd e)

theorem independent : LinearIndependent ℚ ![off, alt] := by
  rw [linearIndependent_fin2]
  refine ⟨alt_ne_zero, fun a e ↦ ?_⟩
  have h : weights (a • alt) = weights off := congrArg weights e
  rw [map_smul, weights_alt, weights_off] at h
  simpa using congrArg Prod.fst h

theorem weights_combination (a b : ℚ) :
    weights (a • off + b • alt) = (a,b) := by
  rw [map_add, map_smul, map_smul, weights_off, weights_alt]
  simp

theorem combination_injective (a b c d : ℚ) :
    a • off + b • alt = c • off + d • alt ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have e := congrArg weights h
    rwa [weights_combination, weights_combination, Prod.mk.injEq] at e
  · rintro ⟨rfl, rfl⟩
    rfl

theorem residual_decomposition (x : Pairs) :
    residual x = (weights x).1 • off + (weights x).2 • alt := by
  apply (matrixAlgEquiv ℂ Bool).injective
  ext j i
  rw [residual_entries, map_add, map_smul, map_smul, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, off_entries, alt_entries, weights_apply]
  cases i <;> cases j <;> simp only [smul_eq_mul, Bool.false_eq_true, Bool.true_eq_false,
    ite_false, ite_true] <;> ring

theorem range_residual :
    LinearMap.range residual = Submodule.span ℚ {off, alt} := by
  ext x
  rw [LinearMap.mem_range, Submodule.mem_span_pair]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_, _, (residual_decomposition y).symm⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨a • off + b • alt, by rw [map_add, map_smul, map_smul, residual_off, residual_alt]⟩

theorem residual_fixed_iff (x : Pairs) : residual x = x ↔ x ∈ LinearMap.range residual := by
  constructor
  · exact fun h ↦ ⟨x, h⟩
  · rintro ⟨y,rfl⟩
    exact LinearMap.congr_fun residual_idempotent y

def residualEquiv : LinearMap.range residual ≃ₗ[ℚ] ℚ × ℚ where
  toFun x := weights x.val
  invFun p := ⟨p.1 • off + p.2 • alt, by
    rw [range_residual, Submodule.mem_span_pair]
    exact ⟨_, _, rfl⟩⟩
  map_add' x y := map_add weights x.val y.val
  map_smul' r x := map_smul weights r x.val
  left_inv x := Subtype.ext ((residual_decomposition x.val).symm.trans
    ((residual_fixed_iff _).mpr x.property))
  right_inv p := weights_combination p.1 p.2

theorem residual_finrank : Module.finrank ℚ (LinearMap.range residual) = 2 := by
  rw [residualEquiv.finrank_eq]
  simp

theorem weights_residual (x : Pairs) : weights (residual x) = weights x := by
  rw [residual_decomposition, weights_combination]

theorem mem_range_residual_iff (x : Pairs) :
    x ∈ LinearMap.range residual ↔ ∀ i, matrixAlgEquiv ℂ Bool x i i = 0 := by
  rw [← residual_fixed_iff]
  constructor
  · intro h i
    simpa only [h, ite_true] using residual_entries x i i
  · intro h
    apply (matrixAlgEquiv ℂ Bool).injective
    ext j i
    rw [residual_entries]
    split
    · subst j
      exact (h i).symm
    · rfl

theorem residualEquiv_apply (x : LinearMap.range residual) :
    residualEquiv x = weights x.val := rfl

theorem residualEquiv_symm_apply (p : ℚ × ℚ) :
    (residualEquiv.symm p).val = p.1 • off + p.2 • alt := rfl

/-- Reverse the ordered pair by actual flat pullback on the split scheme. -/
def reversePair : Module.End ℚ Pairs :=
  chowPullback ℂ ℚ (Prod.swap : Bool × Bool → Bool × Bool)

theorem reversePair_entries (x : Pairs) (i j : Bool) :
    matrixAlgEquiv ℂ Bool (reversePair x) j i = matrixAlgEquiv ℂ Bool x i j :=
  chowCoordinates_pullback ℂ ℚ Prod.swap x (i,j)

theorem reversePair_involutive : Function.Involutive reversePair := by
  intro x
  apply (matrixAlgEquiv ℂ Bool).injective
  ext j i
  rw [reversePair_entries, reversePair_entries]

theorem reversePair_residual (x : Pairs) :
    reversePair (residual x) = residual (reversePair x) := by
  apply (matrixAlgEquiv ℂ Bool).injective
  ext j i
  rw [reversePair_entries, residual_entries, residual_entries, reversePair_entries]
  cases i <;> cases j <;> rfl

theorem reversePair_off : reversePair off = off := by
  apply (matrixAlgEquiv ℂ Bool).injective
  ext j i
  rw [reversePair_entries, off_entries, off_entries]
  cases i <;> cases j <;> rfl

theorem reversePair_alt : reversePair alt = -alt := by
  apply (matrixAlgEquiv ℂ Bool).injective
  ext j i
  rw [reversePair_entries, map_neg, Matrix.neg_apply, alt_entries, alt_entries]
  cases i <;> cases j <;> simp

theorem reversePair_fixed_iff {x : Pairs} (hx : x ∈ LinearMap.range residual) :
    reversePair x = x ↔ x ∈ Submodule.span ℚ {off} := by
  rw [range_residual, Submodule.mem_span_pair] at hx
  obtain ⟨a,b,rfl⟩ := hx
  rw [map_add, map_smul, map_smul, reversePair_off, reversePair_alt, smul_neg,
    ← neg_smul, combination_injective, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨_, h⟩
    have hb := neg_eq_self.mp h
    exact ⟨a, by rw [hb, zero_smul, add_zero]⟩
  · rintro ⟨r,hr⟩
    have hb := congrArg weights hr
    rw [weights_combination, map_smul, weights_off] at hb
    have h : b = 0 := by simpa using (congrArg Prod.snd hb).symm
    simp [h]

theorem reversePair_neg_iff {x : Pairs} (hx : x ∈ LinearMap.range residual) :
    reversePair x = -x ↔ x ∈ Submodule.span ℚ {alt} := by
  rw [range_residual, Submodule.mem_span_pair] at hx
  obtain ⟨a,b,rfl⟩ := hx
  rw [map_add, map_smul, map_smul, reversePair_off, reversePair_alt, smul_neg,
    neg_add, ← neg_smul, ← neg_smul, combination_injective, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨h,_⟩
    have ha := neg_eq_self.mp h.symm
    exact ⟨b, by rw [ha, zero_smul, zero_add]⟩
  · rintro ⟨r,hr⟩
    have ha := congrArg weights hr
    rw [weights_combination, map_smul, weights_alt] at ha
    have h : a = 0 := by simpa using (congrArg Prod.fst ha).symm
    simp [h]

theorem weights_tests (z : ProductH2) : weights (tests z) = (0, test pointMap z) := by
  change weights (pairTests z) = _
  rw [weights_apply, pairTests_entries, pairTests_entries]
  simp only [Bool.true_eq_false, Bool.false_eq_true, ite_false, ite_true]
  apply Prod.ext <;> dsimp <;> ring

theorem residual_tests (z : ProductH2) : residual (tests z) = test pointMap z • alt := by
  rw [residual_decomposition, weights_tests, zero_smul, zero_add]

theorem range_residual_tests :
    LinearMap.range (residual.comp tests) = Submodule.span ℚ {alt} := by
  ext x
  rw [LinearMap.mem_range, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_, (residual_tests z).symm⟩
  · rintro ⟨r,rfl⟩
    refine ⟨r • firstClass, ?_⟩
    rw [LinearMap.comp_apply, residual_tests, map_smul, test_first, smul_eq_mul, mul_one]

theorem mem_range_residual_tests_iff {x : Pairs} (hx : x ∈ LinearMap.range residual) :
    x ∈ LinearMap.range (residual.comp tests) ↔ reversePair x = -x := by
  rw [range_residual_tests, reversePair_neg_iff hx]

/-- A normalized graph test together with one local self-intersection
generates every residual class, including the symmetric generator. -/
theorem normalized_test_generates (z : ProductH2) (hz : test pointMap z = 1) :
    LinearMap.range residual = Submodule.span ℚ
      {chowIntersection ℂ ℚ (residual (tests z) : Correspondence ℂ Bool Bool)
        (residual (tests z)), residual (tests z)} := by
  rw [residual_tests, hz, one_smul, alt_intersection, range_residual]

theorem first_test_generates :
    LinearMap.range residual = Submodule.span ℚ
      {chowIntersection ℂ ℚ (residual (tests firstClass) : Correspondence ℂ Bool Bool)
        (residual (tests firstClass)), residual (tests firstClass)} :=
  normalized_test_generates firstClass (test_first pointMap)

end HodgeConjecture.QuadricResidualPairs

end
