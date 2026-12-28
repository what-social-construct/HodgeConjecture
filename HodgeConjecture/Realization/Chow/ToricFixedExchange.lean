module

public import HodgeConjecture.Geometry.DiagonalComplexPoints
public import HodgeConjecture.Realization.Chow.ToricFixedVertex

/-!
# Transport of flip-fixed families by factor exchange

Toric transpose inverts a translation. On the simultaneous fixed locus
it reverses each ordered vertex label. Equality of labels is sufficient
for transport even for a nonreduced parameter scheme.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.DiagonalToric

open AlgebraicGeometry CategoryTheory ProjectiveToric DiagonalWeights AddMonoidAlgebra

variable {I : Type} [DecidableEq I]

theorem transpose_translation (k : Type) [Field k] (χ : Multiplicative (Lattice I) →* kˣ) :
    transpose k ≫ MonomialAction.act (degree weight) (χ.comp (exponent I).toMultiplicative) =
      MonomialAction.act (degree weight) ((χ⁻¹).comp (exponent I).toMultiplicative) ≫ transpose k := by
  unfold transpose MonomialAction.act MonomialAction.projMap
  rw [← Proj.map_comp, ← Proj.map_comp]
  congr 1
  apply GradedRingHom.ext
  intro x
  rw [← sum_coeff_single x, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have he : (exponent I).toMultiplicative (Multiplicative.ofAdd (transposeMonoid m)) =
      ((exponent I).toMultiplicative (Multiplicative.ofAdd m))⁻¹ := rfl
  rw [GradedRingHom.comp_apply, GradedRingHom.comp_apply,
    MonomialAction.gradedMap_single, gradedTranspose_single, gradedTranspose_single,
    MonomialAction.gradedMap_single, MonoidHom.comp_apply, MonoidHom.comp_apply, he,
    map_inv, MonoidHom.inv_apply, inv_inv]

end HodgeConjecture.DiagonalToric

namespace HodgeConjecture.ToricResidualExclusion

open AlgebraicGeometry CategoryTheory ProjectiveToric DiagonalWeights DiagonalToric

variable {I : Type} [DecidableEq I] [Fintype I] [Nontrivial I]
  {Y : Scheme.{0}} (p : Y ⟶ Spec (.of ℚ))

def transposeFamily (f : FixedFamily I p) : FixedFamily I p := by
  refine ⟨f.val ≫ transpose ℚ, by rw [Category.assoc, transpose_over, f.property.1], ?_⟩
  intro i
  rw [Category.assoc, flipAction, transpose_translation, ← Category.assoc,
    (fixed_iff_all_characters _).mp f.property.2]

theorem transposeFamily_labels (f : FixedFamily I p) (y : Y) :
    (fixedFamilyEquiv p (transposeFamily p f) y).val = (fixedFamilyEquiv p f y).val.swap := by
  have h := (supported_transpose ℚ _ _ _).mpr (fixedFamilyEquiv_supported p f y)
  have e := supported_unique_of_all_flips _ (transposeFamily p f).property.2 y
    (fixedFamilyEquiv_supported p (transposeFamily p f) y) h
  exact Prod.ext e.1 e.2

/-- For a specified change of parameter, transport is exactly the
reversal of the two labels at every point of the parameter scheme. -/
theorem transport_iff_swap (f g : FixedFamily I p) (d : Y ⟶ Y) (hd : d ≫ p = p) :
    f.val ≫ transpose ℚ = d ≫ g.val ↔
      ∀ y, (fixedFamilyEquiv p g (d y)).val = (fixedFamilyEquiv p f y).val.swap := by
  let r : FixedFamily I p := ⟨d ≫ g.val, by rw [Category.assoc, g.property.1, hd],
    fun i ↦ by rw [Category.assoc, g.property.2]⟩
  have hr (y : Y) : fixedFamilyEquiv p r y = fixedFamilyEquiv p g (d y) := by
    have h := supported_unique_of_all_flips r.val r.property.2 y
      (fixedFamilyEquiv_supported p r y) (fixedFamilyEquiv_supported p g (d y))
    exact Subtype.ext (Prod.ext h.1 h.2)
  constructor
  · intro h y
    have he : transposeFamily p f = r := Subtype.ext h
    rw [← hr, ← he, transposeFamily_labels]
  · intro h
    have he : r = transposeFamily p f := by
      apply (fixedFamilyEquiv p).injective
      apply LocallyConstant.ext
      intro y
      rw [hr]
      exact Subtype.ext ((h y).trans (transposeFamily_labels p f y).symm)
    exact congrArg Subtype.val he.symm

/-- It is enough that d preserve the connected component of one point. -/
theorem no_transport_of_component (f : FixedFamily I p) (d : Y ⟶ Y)
    (hd : d ≫ p = p) (y : Y) (hy : d y ∈ connectedComponent y) :
    f.val ≫ transpose ℚ ≠ d ≫ f.val := by
  intro he
  have hs := (transport_iff_swap p f f d hd).mp he y
  have hc := (fixedFamilyEquiv p f).isLocallyConstant
  have h : fixedFamilyEquiv p f (d y) = fixedFamilyEquiv p f y :=
    hc.apply_eq_of_isPreconnected isPreconnected_connectedComponent hy mem_connectedComponent
  rw [h] at hs
  exact (fixedFamilyEquiv p f y).property (congrArg Prod.fst hs)

/-- Existence of a transported fixed family is equivalent to a clopen
decomposition on which the parameter map switches sides. No group
structure on the parameter map is required. -/
theorem exists_transport_iff_clopen (I : Type) [Fintype I] [DecidableEq I] [Nontrivial I]
    (d : Y ⟶ Y) (hd : d ≫ p = p) :
    (∃ f : FixedFamily I p, f.val ≫ transpose ℚ = d ≫ f.val) ↔
      ∃ C : Set Y, IsClopen C ∧ d ⁻¹' C = Cᶜ := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    let s := fixedFamilyEquiv p f
    let e := Fintype.equivFin I
    let A : Set {z : I × I // z.1 ≠ z.2} := {z | e z.val.1 < e z.val.2}
    refine ⟨s ⁻¹' A, ⟨⟨s.isLocallyConstant Aᶜ⟩, s.isLocallyConstant A⟩, ?_⟩
    ext y
    have h : (s (d y)).val = (s y).val.swap := (transport_iff_swap p f f d hd).mp hf y
    change e (s (d y)).val.1 < e (s (d y)).val.2 ↔ ¬e (s y).val.1 < e (s y).val.2
    rw [h, Prod.fst_swap, Prod.snd_swap, not_lt]
    exact (lt_iff_le_and_ne).trans (and_iff_left (e.injective.ne (s y).property.symm))
  · rintro ⟨C, hc, he⟩
    obtain ⟨a,b,hab⟩ := exists_pair_ne I
    let s (y : Y) : {z : I × I // z.1 ≠ z.2} :=
      if y ∈ C then ⟨(a,b),hab⟩ else ⟨(b,a),hab.symm⟩
    have hs : IsLocallyConstant s := by
      refine (IsLocallyConstant.iff_exists_open s).mpr fun y ↦ ?_
      by_cases hy : y ∈ C
      · exact ⟨C, hc.isOpen, hy, fun z hz ↦ by simp [s, hy, hz]⟩
      · refine ⟨Cᶜ, hc.isClosed.isOpen_compl, hy, fun z hz ↦ ?_⟩
        simp [s, hy, show z ∉ C from hz]
    let f := (fixedFamilyEquiv (I := I) p).symm ⟨s,hs⟩
    refine ⟨f, (transport_iff_swap p f f d hd).mpr fun y ↦ ?_⟩
    rw [show fixedFamilyEquiv p f = ⟨s,hs⟩ from Equiv.apply_symm_apply _ _]
    change (s (d y)).val = (s y).val.swap
    have hy : d y ∈ C ↔ y ∉ C := by
      change y ∈ d ⁻¹' C ↔ _
      rw [he]
      rfl
    by_cases h : y ∈ C <;> simp [s, hy, h]

end HodgeConjecture.ToricResidualExclusion
