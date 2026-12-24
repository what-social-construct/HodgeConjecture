module

public import HodgeConjecture.LinearAlgebra.InvolutionSplitting
public import HodgeConjecture.Realization.Chow.ToricSupportedComparison
public import Mathlib.Algebra.Module.Submodule.EqLocus
import Mathlib.Tactic.Module

/-!
# The two transpose signs of a projected residue

For disjoint closed opposite supports, a class carried by the first
support and fixed or negated by transpose is carried by both. Their
common absolute image therefore splits into the two signed subspaces
on the first support. This requires no transfer or choice of cycle map.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ToricSupportedComparison

open AlgebraicGeometry CategoryTheory DiagonalToric SingularCochains InvolutionSplitting

variable {I : Type} [DecidableEq I]

def supportedPlus (F : Set (variety ℚ I)) (m : ℕ) : Submodule ℚ (Betti I m) :=
  LinearMap.range (SingularSupports.forget _ (over F) m) ⊓
    LinearMap.eqLocus (cohomologyPullback (swap I) m).hom LinearMap.id

def supportedMinus (F : Set (variety ℚ I)) (m : ℕ) : Submodule ℚ (Betti I m) :=
  LinearMap.range (SingularSupports.forget _ (over F) m) ⊓
    LinearMap.eqLocus (cohomologyPullback (swap I) m).hom (-LinearMap.id)

variable {F : Set (variety ℚ I)} (hA : IsClosed (over F))
  (hB : IsClosed (over (DiagonalToric.transpose ℚ '' F)))
  (hd : Disjoint (over F) (over (DiagonalToric.transpose ℚ '' F))) (k : ℕ)

local notation "J" => LinearMap.range (SingularSupports.projectedResidue _ hA hB hd k)
local notation "S" => ModuleCat.Hom.hom (cohomologyPullback (swap I) (k + 1))

theorem projectedResidue_signedParts (u : J) :
    average S u.val ∈ supportedPlus F (k + 1) ∧ sign S u.val ∈ supportedMinus F (k + 1) := by
  have hu := (SingularSupports.inf_range_forget_eq_range_projectedResidue _ hA hB hd k).ge
    u.property
  have ht := swap_supported hu.2
  have hτ : DiagonalToric.transpose ℚ '' (DiagonalToric.transpose ℚ '' F) = F := by
    rw [Set.image_image]
    have he : (fun x : variety ℚ I ↦ DiagonalToric.transpose ℚ (DiagonalToric.transpose ℚ x)) =
        id := by
      funext x
      change (DiagonalToric.transpose ℚ ≫ DiagonalToric.transpose ℚ) x = x
      rw [transpose_twice]
      rfl
    rw [he, Set.image_id]
  rw [hτ] at ht
  have hi : S (S u.val) = u.val := by
    change (cohomologyPullback (swap I) (k + 1) ≫ cohomologyPullback (swap I) (k + 1)) u.val = _
    rw [← cohomologyPullback_comp, swap_twice, cohomologyPullback_id]
    rfl
  rw [average_apply, InvolutionSplitting.sign_apply]
  refine ⟨⟨Submodule.smul_mem _ _ (Submodule.add_mem _ hu.1 ht), ?_⟩,
    ⟨Submodule.smul_mem _ _ (Submodule.sub_mem _ hu.1 ht), ?_⟩⟩
  · change S ((1 / 2 : ℚ) • (u.val + S u.val)) = (1 / 2 : ℚ) • (u.val + S u.val)
    rw [map_smul, map_add, hi, add_comm (S u.val) u.val]
  · change S ((1 / 2 : ℚ) • (u.val - S u.val)) = -((1 / 2 : ℚ) • (u.val - S u.val))
    rw [map_smul, map_sub, hi]
    module

theorem sum_mem_projectedResidue (a : supportedPlus F (k + 1))
    (b : supportedMinus F (k + 1)) : a.val + b.val ∈ J := by
  rw [← SingularSupports.inf_range_forget_eq_range_projectedResidue]
  have ha := swap_supported a.property.1
  have hb := swap_supported b.property.1
  have hpa : cohomologyPullback (swap I) (k + 1) a.val = a.val := a.property.2
  have hmb : cohomologyPullback (swap I) (k + 1) b.val = -b.val := b.property.2
  rw [hpa] at ha
  rw [hmb] at hb
  exact ⟨Submodule.add_mem _ a.property.1 b.property.1,
    Submodule.add_mem _ ha ((Submodule.neg_mem_iff _).mp hb)⟩

/-- A projected residue class has a unique decomposition into classes of
the two transpose signs carried by the first support. -/
def projectedResidueSignEquiv :
    J ≃ₗ[ℚ] (supportedPlus F (k + 1) × supportedMinus F (k + 1)) where
  toFun u := (⟨_, (projectedResidue_signedParts hA hB hd k u).1⟩,
    ⟨_, (projectedResidue_signedParts hA hB hd k u).2⟩)
  invFun z := ⟨_, sum_mem_projectedResidue hA hB hd k z.1 z.2⟩
  map_add' u v := Prod.ext (Subtype.ext (map_add (average S) u.val v.val))
    (Subtype.ext (map_add (sign S) u.val v.val))
  map_smul' r u := Prod.ext (Subtype.ext (map_smul (average S) r u.val))
    (Subtype.ext (map_smul (sign S) r u.val))
  left_inv u := Subtype.ext (LinearMap.congr_fun (InvolutionSplitting.sum S) u.val)
  right_inv z := by
    have ha : S z.1.val = z.1.val := z.1.property.2
    have hb : S z.2.val = -z.2.val := z.2.property.2
    apply Prod.ext <;> apply Subtype.ext
    · change average S (z.1.val + z.2.val) = z.1.val
      rw [average_apply, map_add, ha, hb]
      module
    · change sign S (z.1.val + z.2.val) = z.2.val
      rw [InvolutionSplitting.sign_apply, map_add, ha, hb]
      module

theorem projectedResidueSignEquiv_fst (u : J) :
    (projectedResidueSignEquiv hA hB hd k u).1.val =
      (1 / 2 : ℚ) • (u.val + S u.val) := rfl

theorem projectedResidueSignEquiv_snd (u : J) :
    (projectedResidueSignEquiv hA hB hd k u).2.val =
      (1 / 2 : ℚ) • (u.val - S u.val) := rfl

theorem projectedResidueSignEquiv_symm_apply
    (z : supportedPlus F (k + 1) × supportedMinus F (k + 1)) :
    ((projectedResidueSignEquiv hA hB hd k).symm z).val = z.1.val + z.2.val := rfl

end HodgeConjecture.ToricSupportedComparison
