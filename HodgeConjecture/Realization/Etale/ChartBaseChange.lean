module

public import HodgeConjecture.Realization.Etale.RationalChartKernel
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# The signed chart line under field extension

The simultaneous restrictions form one linear map. Exact scalar extension
preserves its kernel. Faithful flatness also reflects equality of the full
diagonal kernel with the signed line.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleRuling

open QuadricEtale EtaleTate
open scoped TensorProduct

section

variable {K V W U : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
  (N : Type*) [Field N] [Algebra K N]

private theorem ker_extended (f : V →ₗ[K] W) :
    LinearMap.ker (f.baseChange N) = (LinearMap.ker f).baseChange N :=
  Module.Flat.ker_lTensor_eq N N f

private theorem span_extended (v : V) :
    (Submodule.span K {v}).baseChange N =
      Submodule.span N {(1 : N) ⊗ₜ[K] v} := by
  rw [Submodule.baseChange_span, Set.image_singleton]
  rfl

private theorem prod_extended_zero (f : V →ₗ[K] W) (g : V →ₗ[K] U) (x : N ⊗[K] V) :
    (f.prod g).baseChange N x = 0 ↔ f.baseChange N x = 0 ∧ g.baseChange N x = 0 := by
  let e := TensorProduct.prodRight K N N W U
  have he : e ((f.prod g).baseChange N x) = (f.baseChange N x, g.baseChange N x) := by
    induction x using TensorProduct.inductionOn with
    | tmul a v => rfl
    | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add, hx, hy]
      rfl
  rw [← e.injective.eq_iff, map_zero, he, Prod.ext_iff]
  rfl

end

variable (ℓ : ℕ) [Fact ℓ.Prime] (N : Type*) [Field N] [Algebra ℚ_[ℓ] N]

/-- The signed line still accounts for precisely the joint kernel of the
diagonal and four chart restrictions over any extension of ℚ_ℓ. -/
theorem rational_signed_baseChange (x : N ⊗[ℚ_[ℓ]] Surface ℓ) :
    ((QuadricEtale.restrict ℓ).baseChange N x = 0 ∧
      ∀ i j, (pull ℓ 2 (corner i j)).baseChange N x = 0) ↔
        x ∈ Submodule.span N {(1 : N) ⊗ₜ[ℚ_[ℓ]] normalizedCycle ℓ} := by
  let c := fun i j ↦ pull ℓ 2 (corner i j)
  let f := (QuadricEtale.restrict ℓ).prod
    (((c false false).prod (c false true)).prod ((c true false).prod (c true true)))
  have hf : LinearMap.ker f = Submodule.span ℚ_[ℓ] {normalizedCycle ℓ} := by
    ext z
    rw [← rational_signed_iff]
    simp only [f, c, LinearMap.ker_prod, Submodule.mem_inf, LinearMap.mem_ker,
      Bool.forall_bool]
  rw [← span_extended, ← hf, ← ker_extended, LinearMap.mem_ker]
  simp only [f, c, prod_extended_zero, Bool.forall_bool]

/-- Scalar extension preserves and reflects the one-chart criterion. -/
theorem kernel_baseChange_iff_rationalCorner :
    LinearMap.ker ((QuadricEtale.restrict ℓ).baseChange N) =
      Submodule.span N {(1 : N) ⊗ₜ[ℚ_[ℓ]] normalizedCycle ℓ} ↔ RationalCorner ℓ := by
  rw [ker_extended, ← span_extended, Submodule.baseChange_inj, kernel_iff_rationalCorner]

end HodgeConjecture.EtaleRuling
