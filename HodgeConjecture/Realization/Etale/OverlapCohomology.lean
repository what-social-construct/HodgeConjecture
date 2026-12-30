module

public import HodgeConjecture.Realization.Etale.AffineCohomology
public import HodgeConjecture.Realization.Etale.PairCohomology
public import HodgeConjecture.Realization.Etale.RootSections

/-!
# The two overlaps with the projective line

For both the affine base and the projective base, the overlap contributes
at most ℓ classes to the kernel of the two chart restrictions in degree two.
The argument over the projective base uses a second Mayer–Vietoris square
over the punctured line.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleRuling

open AlgebraicGeometry CategoryTheory Opposite EtaleCohomology CategoryTheory.Limits
open EtaleLine
open EtaleTate EtalePair

variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem punctured_bound : Bounded (E ℓ 1 Overlap) ℓ :=
  (cylinder_first ℓ).of_injection _ (res_injective ℓ 1 _ _ (atOneA_fst pG))

theorem torus_sections :
    Function.Surjective ((mu ℓ 1).obj.map (fromX pG).op) := by
  have := torusIntegral
  let p := pullback.fst pG pA ≫ pG
  have hs : torusPoint ≫ fromX pG ≫ p = 𝟙 pt := by
    simp only [fromX, baseMap, p, torusPoint, pullback.lift_fst_assoc, Category.comp_id,
      oneG_over]
  intro x
  obtain ⟨a, ha⟩ := mu_sections_surjective _ torusPoint hs ℓ 1 x
  rw [op_comp, Functor.map_comp, AddCommGrpCat.comp_apply] at ha
  exact ⟨_, ha⟩

/-- Restricting to the open torus detects every cylinder class. -/
theorem cylinder_detect (x : E ℓ 1 cylinder) (hx : res ℓ 1 (fromY pG) x = 0) : x = 0 := by
  obtain ⟨a, rfl⟩ := cylinder_generated ℓ x
  rw [res_res, show fromY pG ≫ pullback.fst pG pA = pullback.fst pG pG by
    simp [fromY, baseMap]] at hx
  have h := res_injective ℓ 1 (pullback.fst pG pG) (atOne pG) (pullback.lift_fst _ _ _)
  rw [h (hx.trans (map_zero _).symm), map_zero]

theorem punctured_product_bound : Bounded (E ℓ 1 (pullback pG pL)) ℓ := by
  apply (cylinder_first ℓ).of_injection (res ℓ 1 (left pG))
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply first_eq_zero (mu ℓ 1) (coverSquare pG) (coverSquare_pb pG)
    (coverSquare_mem pG) (torus_sections ℓ) x hx
  apply cylinder_detect
  change res ℓ 1 (fromY pG) (res ℓ 1 (right pG) x) = 0
  have h : fromX pG ≫ left pG = fromY pG ≫ right pG := (coverSquare pG).fac
  rw [res_res, ← h, ← res_res, hx, map_zero]

theorem affine_overlap_bound : Bounded (E ℓ 1 (pullback pA pG)) ℓ :=
  bound_iso ℓ 1 (pullbackSymmetry pA pG) (cylinder_first ℓ)

theorem projective_overlap_bound : Bounded (E ℓ 1 (pullback pL pG)) ℓ :=
  bound_iso ℓ 1 (pullbackSymmetry pL pG) (punctured_product_bound ℓ)

end HodgeConjecture.EtaleRuling
