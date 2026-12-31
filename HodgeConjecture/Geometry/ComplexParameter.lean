module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IsSepClosed
import Mathlib.Analysis.Real.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Algebraic.Cardinality

/-!
# Moving a complex parameter over the algebraic numbers

Swapping two elements of a transcendence basis gives an automorphism of
the complex field fixing every algebraic number.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.ComplexParameter

open Cardinal

/-- The algebraic numbers inside ℂ. -/
abbrev base := ↥(algebraicClosure ℚ ℂ)

instance base_countable : Countable base :=
  mk_le_aleph0_iff.mp ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ base).trans
    (max_le mk_le_aleph0 le_rfl))

instance base_isAlgClosed : IsAlgClosed base := IsAlgClosure.isAlgClosed ℚ

theorem base_isSepClosed : IsSepClosed base := inferInstance

/-- A field endomorphism over the algebraic numbers can move a parameter of ℂ. -/
theorem exists_move : ∃ (σ : ℂ →+* ℂ) (t : ℂ),
    σ.comp (algebraMap base ℂ) = algebraMap base ℂ ∧ σ t ≠ t := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis base ℂ
  have : Nontrivial s := by
    by_contra! h
    have : Countable ℂ := mk_le_aleph0_iff.mp
      ((IsAlgClosed.cardinal_le_max_transcendence_basis' _ hs).trans
        (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl))
    exact (not_countable_iff.mpr (inferInstance : Uncountable ℝ)) Complex.ofReal_injective.countable
  obtain ⟨i, j, hij⟩ := exists_pair_ne s
  let A := Algebra.adjoin base (Set.range ((↑) : s → ℂ))
  let e : A ≃ₐ[base] A := (hs.1.aevalEquiv.symm.trans
    (MvPolynomial.renameEquiv base (Equiv.swap i j))).trans hs.1.aevalEquiv
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let σ := IsAlgClosure.equivOfEquiv ℂ ℂ e.toRingEquiv
  have hσ (y : A) : σ (algebraMap A ℂ y) = algebraMap A ℂ (e y) :=
    IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ e.toRingEquiv y
  refine ⟨σ.toRingHom, i, RingHom.ext fun x ↦ ?_, ?_⟩
  · change σ (algebraMap base ℂ x) = algebraMap base ℂ x
    simpa only [e.commutes, ← IsScalarTower.algebraMap_apply] using hσ (algebraMap base A x)
  · have hm := hσ (hs.1.aevalEquiv (MvPolynomial.X i))
    simp only [A, e, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
      MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Equiv.swap_apply_left,
      hs.1.algebraMap_aevalEquiv, MvPolynomial.aeval_X] at hm
    change σ i ≠ (i : ℂ)
    exact fun h ↦ hij (Subtype.ext (h.symm.trans hm))

end HodgeConjecture.ComplexParameter
