module

public import HodgeConjecture.Geometry.MonomialBaseChange

/-!
# Universal identity and associativity for projective monomial actions

Write D(R) for the character algebra R[L]. We use the standard affine
models Spec D(R) for the torus and Spec D(D(R)) for the product of two
copies. The law diagrams are equalities of scheme morphisms with these
coefficient rings, before specialization at any character.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.MonomialAction

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra HomogeneousLocalization

universe u

variable {M L : Type u} [AddCommMonoid M] [AddCommGroup L]
    (d : M →+ ℕ) (w : M →+ L) {R S : Type u} [CommRing R] [CommRing S]

/-- Twisting the monomials does not change the structural map on the base. -/
@[reassoc]
theorem projMap_toBase (f : R →+* S) (χ : Multiplicative M →* Sˣ) :
    projMap d f χ ≫ toBase d R = toBase d S ≫ Spec.map (CommRingCat.ofHom f) := by
  unfold projMap toBase
  refine (Proj.mapAffineOpenCover _ (irrelevant_le d f χ)).openCover.hom_ext _ _ fun t ↦ ?_
  simp only [Scheme.AffineOpenCover.openCover_f, Proj.mapAffineOpenCover_f,
    Proj.awayι_comp_map_assoc _ _ t.1.2 _ t.2.2, Category.assoc,
    Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  congr 1
  ext r
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    fromZeroRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Away.map, HomogeneousLocalization.map_mk]
  rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
  congr 1
  · change gradedMap d f χ (single 0 r) = single 0 (f r)
    rw [gradedMap_single]
    change single 0 (f r * ↑(χ 1)) = _
    rw [map_one χ, Units.val_one, mul_one]
  · exact Subtype.ext (map_one (gradedMap d f χ))

variable (L) (R : Type u) [CommRing R]

/-- Pullback of functions along the identity section of the torus. -/
def counit : AddMonoidAlgebra R L →+* R :=
  liftNCRingHom (RingHom.id R) 1 (fun _ _ ↦ Commute.all _ _)

theorem counit_single (l : L) (r : R) : counit L R (single l r) = r := by
  rw [counit, liftNCRingHom_single, MonoidHom.one_apply, mul_one, RingHom.id_apply]

/-- Pullback of characters along multiplication of the two torus factors. -/
def coproduct : AddMonoidAlgebra R L →+* AddMonoidAlgebra (AddMonoidAlgebra R L) L :=
  liftNCRingHom (algebraMap R (AddMonoidAlgebra (AddMonoidAlgebra R L) L))
    ((algebraMap (AddMonoidAlgebra R L) (AddMonoidAlgebra (AddMonoidAlgebra R L) L)).toMonoidHom.comp
      (AddMonoidAlgebra.of R L) * AddMonoidAlgebra.of (AddMonoidAlgebra R L) L)
    (fun _ _ ↦ Commute.all _ _)

theorem coproduct_single (l : L) (r : R) :
    coproduct L R (single l r) = single l (single l r) := by
  rw [coproduct, liftNCRingHom_single]
  change single 0 (single 0 r) * (single 0 (single l 1) * single l 1) = _
  rw [single_mul_single, zero_add, mul_one, single_mul_single, zero_add,
    single_mul_single, zero_add, mul_one]

variable {L}

/-- The unit diagram as a scheme equality on Proj. -/
theorem unit_law :
    projMap d (counit L R) 1 ≫ actionMap d w R = 𝟙 _ := by
  rw [universal_specialization]
  have hc : (counit L R).comp (algebraMap R (AddMonoidAlgebra R L)) = RingHom.id R :=
    RingHom.ext fun r ↦ counit_single L R 0 r
  have ht : transport (counit L R) (universal w R) = 1 := by
    apply MonoidHom.ext
    intro m
    apply Units.ext
    exact counit_single L R (w m.toAdd) 1
  rw [hc, ht, projMap_id]

/-- Pull back along torus multiplication or successively act by the two
universal characters. The resulting morphisms agree on the whole Proj. -/
theorem associativity_law :
    projMap d (coproduct L R) 1 ≫ actionMap d w R =
      actionMap d w (AddMonoidAlgebra R L) ≫ actionMap d w R := by
  rw [universal_specialization, actionMap, actionMap, projMap_comp]
  let f := algebraMap (AddMonoidAlgebra R L) (AddMonoidAlgebra (AddMonoidAlgebra R L) L)
  have hc : (coproduct L R).comp (algebraMap R (AddMonoidAlgebra R L)) =
      f.comp (algebraMap R (AddMonoidAlgebra R L)) :=
    RingHom.ext fun r ↦ coproduct_single L R 0 r
  rw [hc]
  congr 1
  · apply MonoidHom.ext
    intro m
    apply Units.ext
    change coproduct L R (single (w m.toAdd) 1) =
      single 0 (single (w m.toAdd) 1) * single (w m.toAdd) 1
    rw [coproduct_single, single_mul_single, zero_add, mul_one]

end HodgeConjecture.MonomialAction

end
