module

public import HodgeConjecture.Cycles.FunctionFieldMap
public import HodgeConjecture.Cycles.LowDimensionalDimensionFunction
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

@[expose] public section

/-!
# Finiteness of dominant proper maps of integral curves

A nongeneric point on an integral curve is closed. A proper map sends
these points to closed points, so only the generic point can lie over
the generic point of the target. The other fibers are proper closed
subsets of the Noetherian source curve and hence finite.
-/

set_option autoImplicit false

namespace HodgeConjecture.SchemeCycles

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

variable {C Y : Scheme.{u}} [IsIntegral C] [IsIntegral Y]

/-- A nongeneric point on an integral scheme of dimension at most one is closed. -/
theorem isClosed_singleton_of_curve_ne_genericPoint (hC : topologicalKrullDim C ≤ 1)
    {x : C} (hx : x ≠ genericPoint C) : IsClosed ({x} : Set C) := by
  have hlt : x < genericPoint C :=
    ⟨genericPoint_specializes x, fun h ↦ hx ((genericPoint_specializes x).antisymm h).eq.symm⟩
  have hx0 := (point_height_eq_zero_and_eq_one_of_lt C hC hlt).1
  apply closure_subset_iff_isClosed.mp
  intro z hz
  have h : x ⤳ z := specializes_iff_mem_closure.mpr hz
  have h' : z ⤳ x := Order.height_eq_zero.mp hx0 h
  exact (h'.antisymm h).eq

/-- A closed subset of a Noetherian integral curve missing its generic point is finite. -/
theorem finite_of_curve_closed_notMem_genericPoint [IsNoetherian C]
    (hC : topologicalKrullDim C ≤ 1) {s : Set C} (hs : IsClosed s)
    (hη : genericPoint C ∉ s) : s.Finite := by
  obtain ⟨S, hfin, hcl, hirr, rfl⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hs
  apply hfin.sUnion
  intro t ht
  have h := (hirr t ht).isGenericPoint_genericPoint (hcl t ht)
  have hne : (hirr t ht).genericPoint ≠ genericPoint C := by
    intro he
    exact hη (Set.mem_sUnion.mpr ⟨t, ht, he ▸ h.mem⟩)
  rw [← h.def, (isClosed_singleton_of_curve_ne_genericPoint hC hne).closure_eq]
  exact Set.finite_singleton _

/-- A dominant proper map between integral curves with Noetherian source is finite. -/
theorem isFinite_of_dominant_proper_curve [IsNoetherian C] (g : C ⟶ Y)
    [IsProper g] [IsDominant g] (hC : topologicalKrullDim C = 1)
    (hY : topologicalKrullDim Y = 1) : IsFinite g := by
  suffices LocallyQuasiFinite g from IsFinite.of_isProper_of_locallyQuasiFinite g
  apply LocallyQuasiFinite.of_finite_preimage_singleton g
  intro y
  by_cases hy : y = genericPoint Y
  · subst y
    apply (Set.finite_singleton (genericPoint C)).subset
    intro x hx
    change g x = genericPoint Y at hx
    change x = genericPoint C
    by_contra hne
    have hclosed := g.isClosedMap _ (isClosed_singleton_of_curve_ne_genericPoint hC.le hne)
    rw [Set.image_singleton, hx] at hclosed
    have h := genericPoint_height_eq_topologicalKrullDim Y
    rw [Scheme.height_of_isClosed hclosed, hY] at h
    exact zero_ne_one h
  · apply finite_of_curve_closed_notMem_genericPoint hC.le
    · exact (isClosed_singleton_of_curve_ne_genericPoint hY.le hy).preimage g.continuous
    · intro h
      exact hy (h.symm.trans (genericPoint_eq_of_isDominant g))

end HodgeConjecture.SchemeCycles
