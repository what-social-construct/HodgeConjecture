module

public import HodgeConjecture.Geometry.MonomialActionLaws
public import HodgeConjecture.Geometry.CharacterBaseChange
public import HodgeConjecture.Geometry.DiagonalTranslation

/-!
# The universal torus action restricts to torus multiplication

The parameter and the acting torus have the same character group. The
two commuting projection squares and the multiplication square below
hold for schemes, with no assumptions on rational points.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.MonomialAction

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra
open MonomialChart (torusMap torusMap_projMap translate translate_single)

universe u

variable {M L : Type u} [AddCommMonoid M] [AddCommGroup L]
    (d : M →+ ℕ) (w : M →+ L) (s : M) (hs : d s = 1) (hz : w s = 0)
    (R : Type u) [CommRing R]

/-- The parametrization lies over the coefficient scheme. -/
theorem torusMap_toBase :
    torusMap d w s hs hz R ≫ toBase d R =
      Spec.map (CommRingCat.ofHom (algebraMap R (AddMonoidAlgebra R L))) := by
  unfold torusMap MonomialChart.specToProj
  rw [Category.assoc, inclusion_toBase, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change MonomialChart.evaluateAway _ _ _ (MonomialChart.mapDomain_coordinate w s hz R)
    (MonomialChart.scalar d R s hs r) = _
  rw [MonomialChart.scalar_apply, MonomialChart.normalize_single,
    MonomialChart.evaluateAway_mk]
  change mapDomain w (single (0 : M) r) = single (0 : L) r
  rw [mapDomain_single, map_zero]

variable {R} {S : Type u} [CommRing S]

theorem translate_one (p : R →+* S) :
    translate p (1 : Multiplicative L →* Sˣ) = mapRingHom L p := by
  apply RingHom.ext
  intro x
  rw [← sum_coeff_single x, Finsupp.sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [translate_single, MonoidHom.one_apply, Units.val_one, mul_one, mapRingHom_single]

/-- The parametrization commutes with scalar extension. -/
theorem torusMap_baseChange (p : R →+* S) :
    torusMap d w s hs hz S ≫ projMap d p 1 =
      Spec.map (CommRingCat.ofHom (mapRingHom L p)) ≫ torusMap d w s hs hz R := by
  have h := torusMap_projMap d w s hs hz p (1 : Multiplicative L →* Sˣ)
  rw [translate_one] at h
  exact h

variable (R)

theorem translate_universal (L : Type u) [AddCommGroup L] :
    translate (algebraMap R (AddMonoidAlgebra R L)) (AddMonoidAlgebra.of R L).toHomUnits =
      coproduct L R := by
  apply RingHom.ext
  intro x
  rw [← sum_coeff_single x, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [translate_single, coproduct_single]
  change single m (single 0 (x.coeff m) * single m 1) = _
  rw [single_mul_single, zero_add, mul_one]

/-- The torus multiplication diagram, on Spec R[L][L]. -/
theorem torusMap_actionMap :
    torusMap d w s hs hz (AddMonoidAlgebra R L) ≫ actionMap d w R =
      Spec.map (CommRingCat.ofHom (coproduct L R)) ≫ torusMap d w s hs hz R := by
  have h := torusMap_projMap d w s hs hz (algebraMap R (AddMonoidAlgebra R L))
    (AddMonoidAlgebra.of R L).toHomUnits
  rw [translate_universal] at h
  exact h

end HodgeConjecture.MonomialAction

end
