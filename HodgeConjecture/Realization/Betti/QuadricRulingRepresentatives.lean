module

public import HodgeConjecture.Realization.Betti.QuadricResidualPairs

/-!
# From ordered residual pairs to the two rulings

On a two-sheet set the source projection identifies the unequal pairs
with the sheets. Its inverse is the graph of the other-sheet map. We
use the actual proper pushforwards in both directions, then assign the
false sheet to the vertical ruling and the true sheet to the horizontal
ruling, as in QuadricCollision.sheetClasses.

The two paths to absolute cohomology start with the rational divisor
classes and with the supported Thom classes respectively. Neither path
requires a choice of inverse to a cycle-class map.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricRulingRepresentatives

open SplitChowCorrespondence QuadricCollision QuadricResidualPairs
open ProjectiveLineProductBetti ProjectiveLineProductGraph
open ProjectiveLineProductChowFiberRealization ProjectiveLineProductRulingSupport
open ProjectiveLineProductChow QuadricReflection

abbrev Plane := LinearMap.range residual
abbrev Sheets := SplitZeroCycles.Chow ℂ Bool ℚ
abbrev Supported := SingularSupports.Supported ProductSpace F 2

open SplitZeroCycles in
/-- Proper push along the first projection after removing the diagonal. -/
def source : Pairs →ₗ[ℚ] Sheets :=
  (chowPushforward ℂ ℚ (Prod.fst : Bool × Bool → Bool)).comp residual

/-- Push along the graph of the nonidentity permutation. -/
def graphPush : Sheets →ₗ[ℚ] Pairs :=
  SplitZeroCycles.chowPushforward ℂ ℚ (fun i : Bool ↦ (i,!i))

open SplitZeroCycles in
theorem source_apply (x : Pairs) (i : Bool) :
    chowCoordinates ℂ Bool ℚ (source x) i = matrixAlgEquiv ℂ Bool x (!i) i := by
  change chowCoordinates ℂ Bool ℚ (chowPushforward ℂ ℚ Prod.fst (residual x)) i = _
  rw [chowCoordinates_pushforward, Fintype.sum_prod_type]
  have h (s t : Bool) : chowCoordinates ℂ _ ℚ (residual x) (s,t) =
      if s = t then 0 else matrixAlgEquiv ℂ Bool x t s := residual_entries x s t
  cases i <;> simp [h]

open SplitZeroCycles in
theorem graphPush_entries (z : Sheets) (i j : Bool) :
    matrixAlgEquiv ℂ Bool (graphPush z) j i =
      if i = j then 0 else chowCoordinates ℂ Bool ℚ z i := by
  change chowCoordinates ℂ _ ℚ (chowPushforward ℂ ℚ (fun s : Bool ↦ (s,!s)) z) (i,j) = _
  rw [chowCoordinates_pushforward]
  cases i <;> cases j <;> simp

theorem graphPush_source (x : Pairs) : graphPush (source x) = residual x := by
  apply (matrixAlgEquiv ℂ Bool).injective
  ext j i
  rw [graphPush_entries,source_apply,residual_entries]
  cases i <;> cases j <;> simp only [Bool.not_true, Bool.not_false, Bool.true_eq_false,
    Bool.false_eq_true, ite_true, ite_false]

theorem source_graphPush (z : Sheets) : source (graphPush z) = z := by
  apply (SplitZeroCycles.chowCoordinates ℂ Bool ℚ).injective
  funext i
  rw [source_apply,graphPush_entries]
  cases i <;> rfl

theorem graphPush_mem (z : Sheets) : graphPush z ∈ Plane := by
  rw [mem_range_residual_iff]
  intro i
  rw [graphPush_entries, ite_eq_left rfl]

/-- The full off-diagonal plane, including its symmetric line. -/
def sourceEquiv : Plane ≃ₗ[ℚ] Sheets where
  toFun x := source x.val
  invFun z := ⟨graphPush z,graphPush_mem z⟩
  left_inv x := Subtype.ext ((graphPush_source x.val).trans ((residual_fixed_iff _).mpr x.property))
  right_inv := source_graphPush
  map_add' x y := map_add source x.val y.val
  map_smul' r x := map_smul source r x.val

def twoCoordinates : (Bool → ℚ) ≃ₗ[ℚ] ℚ × ℚ where
  toFun u := (u false,u true)
  invFun ab i := if i then ab.2 else ab.1
  left_inv u := by funext i; cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coefficients : Pairs →ₗ[ℚ] ℚ × ℚ :=
  twoCoordinates.toLinearMap.comp
    ((SplitZeroCycles.chowCoordinates ℂ Bool ℚ).toLinearMap.comp source)

theorem coefficients_apply (x : Pairs) :
    coefficients x = (matrixAlgEquiv ℂ Bool x true false, matrixAlgEquiv ℂ Bool x false true) :=
  Prod.ext (source_apply x false) (source_apply x true)

theorem coefficients_reverse (x : Pairs) :
    coefficients (reversePair x) = (coefficients x).swap := by
  rw [coefficients_apply,coefficients_apply,reversePair_entries,reversePair_entries]
  rfl

/-- A linear combination of the two rational divisor classes. -/
def chow : Pairs →ₗ[ℚ] Chow := fiberChowSection.comp coefficients

/-- The same coefficients applied to the two relative Thom lifts. -/
def lift : Pairs →ₗ[ℚ] Supported where
  toFun x := (coefficients x).1 • firstLift + (coefficients x).2 • secondLift
  map_add' x y := by
    simp only [map_add, Prod.fst_add, Prod.snd_add, add_smul]
    abel
  map_smul' r x := by
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add, smul_assoc]

/-- Transfer on the split scheme followed by the existing ruling comparison. -/
def betti : Pairs →ₗ[ℚ] ProductH2 :=
  sheetClasses.comp ((SplitBetti.cycleClass Bool).toLinearMap.comp source)

theorem betti_transfer (x : Pairs) :
    betti x = sheetClasses (SplitBetti.pushforward Prod.fst
      (SplitBetti.cycleClass (Bool × Bool) (residual x))) := by
  rw [← SplitBetti.cycleClass_pushforward]
  rfl

theorem betti_apply (x : Pairs) :
    betti x = (coefficients x).1 • firstClass + (coefficients x).2 • secondClass := by
  rw [betti, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    sheetClasses_apply, SplitBetti.coordinates_cycleClass]
  rfl

theorem chow_square (x : Pairs) : ordinaryChowCycleClass (chow x) = betti x := by
  change ordinaryChowCycleClass ((coefficients x).1 • firstZeroRationalChowClass ℂ +
    (coefficients x).2 • secondZeroRationalChowClass ℂ) = _
  rw [map_add, map_smul, map_smul, ordinaryChowCycleClass_first, ordinaryChowCycleClass_second,
    betti_apply]

theorem supported_square (x : Pairs) :
    SingularSupports.forget ProductSpace F 2 (lift x) = betti x := by
  change SingularSupports.forget ProductSpace F 2
    ((coefficients x).1 • firstLift + (coefficients x).2 • secondLift) = _
  rw [map_add, map_smul, map_smul, forget_firstLift, forget_secondLift, betti_apply]

theorem chow_reverse (x : Pairs) : chow (reversePair x) = swapChow (chow x) := by
  rw [chow, LinearMap.comp_apply, LinearMap.comp_apply, coefficients_reverse]
  exact (swapChow_section _ _).symm

theorem lift_apply (x : Pairs) :
    lift x = (coefficients x).1 • firstLift + (coefficients x).2 • secondLift := rfl

theorem lift_reverse (x : Pairs) : lift (reversePair x) = swapSupported (lift x) := by
  rw [lift_apply, coefficients_reverse, lift_apply, map_add, map_smul, map_smul,
    swapSupported_firstLift, swapSupported_secondLift, add_comm]
  rfl

theorem betti_reverse (x : Pairs) : betti (reversePair x) = swap (betti x) := by
  rw [← supported_square, lift_reverse, forget_swapSupported, supported_square]

/-- Bijection with the actual rational divisor Chow quotient. -/
def chowEquiv : Plane ≃ₗ[ℚ] Chow :=
  ((sourceEquiv.trans (SplitZeroCycles.chowCoordinates ℂ Bool ℚ)).trans twoCoordinates).trans
    (fiberChowEquiv fiberChowSection_injective)

theorem chowEquiv_apply (x : Plane) : chowEquiv x = chow x.val := rfl

/-- Coverage uses the existing topological spanning computation for the
product. The construction of this equivalence does not invert the divisor
cycle-class map. -/
def bettiEquiv : Plane ≃ₗ[ℚ] ProductH2 :=
  (sourceEquiv.trans (SplitBetti.cycleClass Bool)).trans
    (LinearEquiv.ofBijective sheetClasses sheetClasses_bijective)

theorem bettiEquiv_apply (x : Plane) : bettiEquiv x = betti x.val := rfl

theorem forget_lift_equiv (x : Plane) :
    SingularSupports.forget ProductSpace F 2 (lift x.val) = bettiEquiv x := supported_square _

def liftEquiv : Plane ≃ₗ[ℚ] Supported :=
  bettiEquiv.trans (LinearEquiv.ofBijective _ forget_bijective).symm

theorem liftEquiv_apply (x : Plane) : liftEquiv x = lift x.val := by
  apply forget_bijective.1
  rw [forget_lift_equiv]
  exact (LinearEquiv.ofBijective _ forget_bijective).apply_symm_apply _

/-- The same pair is recovered from either the algebraic representative
or its supported realization. -/
theorem recover_chow (x : Pairs) : (chowEquiv.symm (chow x)).val = residual x := by
  let z : Plane := ⟨residual x,x,rfl⟩
  have h : chowEquiv z = chow x := by
    rw [chowEquiv_apply, chow, LinearMap.comp_apply, LinearMap.comp_apply,
      coefficients_apply, coefficients_apply]
    change fiberChowSection (matrixAlgEquiv ℂ Bool (residual x) true false,
      matrixAlgEquiv ℂ Bool (residual x) false true) = _
    rw [residual_entries, residual_entries, ite_eq_right (by decide : false ≠ true),
      ite_eq_right (by decide : true ≠ false)]
  rw [← h, LinearEquiv.symm_apply_apply]

theorem recover_betti (x : Pairs) : (bettiEquiv.symm (betti x)).val = residual x := by
  have h : bettiEquiv.symm (betti x) = chowEquiv.symm (chow x) := by
    apply bettiEquiv.injective
    rw [LinearEquiv.apply_symm_apply, bettiEquiv_apply, ← chow_square, ← chow_square,
      ← chowEquiv_apply, LinearEquiv.apply_symm_apply]
  rw [h,recover_chow]

theorem recover_lift (x : Pairs) : (liftEquiv.symm (lift x)).val = residual x := by
  have h : liftEquiv.symm (lift x) = bettiEquiv.symm (betti x) := by
    apply liftEquiv.injective
    rw [LinearEquiv.apply_symm_apply,liftEquiv_apply]
    apply forget_bijective.1
    rw [supported_square,forget_lift_equiv,LinearEquiv.apply_symm_apply]
  rw [h,recover_betti]

theorem chow_unique (x : Pairs) (z : Chow) :
    ordinaryChowCycleClass z = betti x ↔ z = chow x := by
  rw [← chow_square, ordinaryChowCycleClass_injective.eq_iff]

theorem supported_unique (x : Pairs) (γ : Supported) :
    SingularSupports.forget ProductSpace F 2 γ = betti x ↔ γ = lift x := by
  rw [← supported_square, forget_bijective.1.eq_iff]

end HodgeConjecture.QuadricRulingRepresentatives
