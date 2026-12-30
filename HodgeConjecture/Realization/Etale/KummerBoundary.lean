module

public import HodgeConjecture.Realization.Etale.BigSmallBoundary
public import HodgeConjecture.Realization.Etale.BigSmallZero
public import HodgeConjecture.Realization.Etale.KummerQuotient

/-!
# Kummer boundaries as Yoneda products

On a complex scheme, postcomposition by the absolute quotient extension
computes both Kummer boundaries used in the line comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleTate

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Opposite EtaleCohomology

attribute [local instance] smallGrothendieck grothendieck

variable {X : Scheme.{0}} (p : X ⟶ Spec (.of ℂ)) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)

theorem stage_bigKummer_boundary (i : ℕ) (x : H (bigKummer ℓ n).X₃ i X) :
    stageEquiv ℓ (i + 1) X n (Ext.comp x (bigKummer_exact ℓ n).extClass rfl) =
      Sheaf.H.δ (kummerSequence_exact p (ℓ ^ n) (pow_pos (Fact.out : ℓ.Prime).pos n))
        i (i + 1) rfl (Sheaf.H.map (restrictUnitsIso X).hom i
          (bigSmall X bigUnits i (((cohomology i).map (quotientToUnits ℓ n)).app (op X) x))) := by
  let hs := bigKummer_exact ℓ n
  let ht := kummerSequence_exact p (ℓ ^ n) (pow_pos (Fact.out : ℓ.Prime).pos n)
  change Sheaf.H.map (restrictMuIso ℓ n X).hom (i + 1)
    (bigSmall X (bigKummer ℓ n).X₁ (i + 1) (Ext.comp x hs.extClass rfl)) = _
  rw [bigSmall_boundary, bigSmall_natural, ← Sheaf.H.map_comp_apply]
  exact (Sheaf.H.δ_naturality i (i + 1) rfl (hs.map_of_exact (restrictSmall X)) ht
    (restrictBigKummer X ℓ n) (bigSmall X _ i x)).symm

theorem kummer_of_quotient (x : H (bigKummer ℓ n).X₃ 1 X) :
    kummer p ℓ n (((cohomology 1).map (quotientToUnits ℓ n)).app (op X) x) =
      Ext.comp x (bigKummer_exact ℓ n).extClass rfl := by
  apply (stageEquiv ℓ 2 X n).injective
  rw [stage_kummer]
  exact (stage_bigKummer_boundary p ℓ n 1 x).symm

theorem kummerUnits_of_quotient (u : bigUnits.obj.obj (op X)) (x : H (bigKummer ℓ n).X₃ 0 X)
    (hx : ((cohomology 0).map (quotientToUnits ℓ n)).app (op X) x =
      Ext.mk₀ ((freeSections X bigUnits).symm u)) :
    kummerUnits p ℓ n u = Ext.comp x (bigKummer_exact ℓ n).extClass rfl := by
  apply (stageEquiv ℓ 1 X n).injective
  rw [stage_kummerUnits]
  have h := stage_bigKummer_boundary p ℓ n 0 x
  rw [hx, bigSmall_freeSections] at h
  exact h.symm

/-- A degree-one extension acting on the source and the Kummer extension
acting on the coefficients give the same composite in either order. -/
theorem kummer_precomp {U : Scheme.{0}} (q : U ⟶ Spec (.of ℂ))
    (e : Ext.{1} (free.obj X) (free.obj U) 1) (u : bigUnits.obj.obj (op U)) :
    kummer p ℓ n (e.comp (Ext.mk₀ ((freeSections U bigUnits).symm u)) (add_zero 1)) =
      e.comp (kummerUnits q ℓ n u) rfl := by
  let g := quotientToUnits ℓ n
  obtain ⟨x, hx⟩ := (bijective_of_restrict_iso U g (restrict_quotientToUnits q ℓ n) 0).surjective
    (Ext.mk₀ ((freeSections U bigUnits).symm u))
  let y : H (bigKummer ℓ n).X₃ 1 X := e.comp x (add_zero 1)
  have hy : ((cohomology 1).map g).app (op X) y =
      e.comp (Ext.mk₀ ((freeSections U bigUnits).symm u)) (add_zero 1) := by
    change (e.comp x (add_zero 1)).comp (Ext.mk₀ g) (add_zero 1) = _
    rw [Ext.comp_assoc_of_third_deg_zero]
    exact congrArg (fun z : H bigUnits 0 U ↦ e.comp z (add_zero 1)) hx
  rw [← hy, kummer_of_quotient p ℓ n y, kummerUnits_of_quotient q ℓ n u x hx]
  exact Ext.comp_assoc_of_second_deg_zero e x (bigKummer_exact ℓ n).extClass rfl

end HodgeConjecture.EtaleTate
