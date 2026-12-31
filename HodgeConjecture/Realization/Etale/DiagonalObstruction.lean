module

public import HodgeConjecture.Realization.Etale.RationalChartKernel
public import HodgeConjecture.Realization.Etale.TateObstruction

/-!
# Kummer obstructions in the diagonal kernel

The rational Kummer obstruction vanishes exactly on the joint chart
kernel. Its restriction to the diagonal kernel surjects onto the
corresponding kernel on rational Tate modules of H² of the units.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleRuling

open AlgebraicGeometry CategoryTheory EtaleCohomology EtaleAdic EtaleTate QuadricEtale
open scoped TensorProduct

variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem integralObstruction_zero_iff (x : integral ℓ 2 quadric) :
    integralObstruction ℓ quadric x = 0 ↔ ∀ i j, integralPull ℓ 2 (corner i j) x = 0 := by
  constructor
  · intro h i j
    apply Subtype.ext
    funext n
    apply (chartZeroAt_iff_obstruction ℓ n (x.val n)).mpr _ i j
    exact congrArg (fun z : Tate ℓ (H bigUnits 2 quadric) ↦ z.entry n) h
  · intro h
    apply Tate.ext
    intro n
    apply (chartZeroAt_iff_obstruction ℓ n (x.val n)).mp
    exact fun i j ↦ congrArg (fun t : integral ℓ 2 plane ↦ t.val n) (h i j)

private theorem unit_tensor_charts (x : integral ℓ 2 quadric) :
    rationalObstruction ℓ quadric ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] x) = 0 ↔
      ∀ i j, pull ℓ 2 (corner i j) ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] x) = 0 := by
  rw [rationalObstruction_tmul, Tate.one_tmul_eq_zero]
  constructor
  · intro h i j
    rw [pull, LinearMap.baseChange_tmul, (integralObstruction_zero_iff ℓ x).mp h,
      TensorProduct.tmul_zero]
  · intro h
    apply Tate.ext
    intro n
    change (integralObstruction ℓ quadric x).entry n = 0
    apply detect_torsion ℓ n _ ((integralObstruction ℓ quadric x).val n).property
    intro i j
    have he := congrArg (rationalObstruction ℓ plane) (h i j)
    rw [map_zero, pull, LinearMap.baseChange_tmul, rationalObstruction_tmul,
      Tate.one_tmul_eq_zero, integralObstruction_natural] at he
    exact congrArg (fun z : Tate ℓ (H bigUnits 2 plane) ↦ z.entry n) he

theorem rationalObstruction_zero_iff (x : Surface ℓ) :
    rationalObstruction ℓ quadric x = 0 ↔ ∀ i j, pull ℓ 2 (corner i j) x = 0 := by
  obtain ⟨⟨y, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ_[ℓ])
    (TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] (integral ℓ 2 quadric) 1) x
  change s.val • x = (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] y at hs
  rw [← algebraMap_smul ℚ_[ℓ]] at hs
  have he := unit_tensor_charts ℓ y
  rw [← hs] at he
  simpa only [map_smul, smul_eq_zero, or_iff_right (IsLocalization.map_units ℚ_[ℓ] s).ne_zero]
    using he

/-- The full rational chart test only sees compatible obstructions. -/
theorem rationalCorner_iff_tate :
    RationalCorner ℓ ↔ Subsingleton (Tate ℓ (H bigUnits 2 quadric)) := by
  rw [rationalCorner_iff_all]
  constructor
  · intro h
    have hz (z : Tate ℓ (H bigUnits 2 quadric)) : z = 0 := by
      obtain ⟨x, rfl⟩ := integralObstruction_surjective ℓ pQ z
      have he := (rationalObstruction_zero_iff ℓ ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] x)).mpr (h _)
      rwa [rationalObstruction_tmul, Tate.one_tmul_eq_zero] at he
    exact ⟨fun a b ↦ (hz a).trans (hz b).symm⟩
  · intro h x
    apply (rationalObstruction_zero_iff ℓ x).mp
    have he : integralObstruction ℓ quadric = 0 :=
      LinearMap.ext fun _ ↦ h.elim _ _
    rw [rationalObstruction, he, LinearMap.baseChange_zero, LinearMap.zero_apply]

/-- Restrict the obstruction to classes vanishing on the diagonal. -/
def diagonalObstruction : LinearMap.ker (QuadricEtale.restrict ℓ) →ₗ[ℚ_[ℓ]]
    LinearMap.ker (rationalTatePull ℓ Δ) where
  toFun x := ⟨rationalObstruction ℓ quadric x.val, by
    rw [LinearMap.mem_ker, ← rationalObstruction_natural,
      show pull ℓ 2 Δ x.val = 0 from x.property, map_zero]⟩
  map_add' x y := Subtype.ext (map_add (rationalObstruction ℓ quadric) x.val y.val)
  map_smul' a x := Subtype.ext (map_smul (rationalObstruction ℓ quadric) a x.val)

theorem diagonalObstruction_apply (x : LinearMap.ker (QuadricEtale.restrict ℓ)) :
    (diagonalObstruction ℓ x).val = rationalObstruction ℓ quadric x.val := rfl

/-- Correct any lift by a ruling pullback to make it vanish on the diagonal. -/
theorem diagonalObstruction_surjective : Function.Surjective (diagonalObstruction ℓ) := by
  intro z
  obtain ⟨x, hx⟩ := rationalObstruction_surjective ℓ pQ z.val
  refine ⟨⟨x - second ℓ (QuadricEtale.restrict ℓ x), ?_⟩, ?_⟩
  · rw [LinearMap.mem_ker, map_sub, restrict_second, sub_self]
  · apply Subtype.ext
    change rationalObstruction ℓ quadric (x - second ℓ (QuadricEtale.restrict ℓ x)) = _
    have hd : rationalObstruction ℓ line (QuadricEtale.restrict ℓ x) = 0 := by
      rw [QuadricEtale.restrict, rationalObstruction_natural, hx]
      exact z.property
    rw [map_sub, second, rationalObstruction_natural, hd, map_zero, sub_zero, hx]

theorem diagonalObstruction_zero_iff (x : LinearMap.ker (QuadricEtale.restrict ℓ)) :
    diagonalObstruction ℓ x = 0 ↔
      x.val ∈ Submodule.span ℚ_[ℓ] {normalizedCycle ℓ} := by
  rw [← rational_signed_iff, and_iff_right (show QuadricEtale.restrict ℓ x.val = 0
    from x.property), ← rationalObstruction_zero_iff]
  exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

end HodgeConjecture.EtaleRuling
