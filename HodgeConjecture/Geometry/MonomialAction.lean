module

public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-!
# Character actions on projective monoid schemes

Both the coefficient ring and the character can vary. The construction
works over arbitrary commutative rings, including rings with nilpotents.
It acts on the full projective scheme by graded maps.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.MonomialAction

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra

universe u

variable {M : Type u} [AddCommMonoid M] {R S U : Type u}
    [CommRing R] [CommRing S] [CommRing U]

/-- A character rescales every monomial by a unit. -/
def scale (χ : Multiplicative M →* Rˣ) : AddMonoidAlgebra R M →ₐ[R] AddMonoidAlgebra R M :=
  AddMonoidAlgebra.lift R _ M {
    toFun m := single m.toAdd (χ m : R)
    map_one' := by rw [map_one χ, Units.val_one]; rfl
    map_mul' m n := by rw [map_mul χ, Units.val_mul, single_mul_single]; rfl
  }

theorem scale_single (χ : Multiplicative M →* Rˣ) (m : M) (r : R) :
    scale χ (single m r) = single m (r * χ (.ofAdd m)) := by
  rw [scale, lift_single]
  change r • single m (χ (.ofAdd m) : R) = _
  rw [smul_single, smul_eq_mul]

variable (d : M →+ ℕ)

/-- The grading on the projective family at the given coefficient ring. -/
abbrev grades (R : Type u) [CommRing R] := gradeBy R d

/-- Change coefficients and twist by a character in the new coefficients. -/
def gradedMap (f : R →+* S) (χ : Multiplicative M →* Sˣ) :
    grades d R →+*ᵍ grades d S where
  toRingHom := (scale χ).toRingHom.comp (mapRingHom M f)
  map_mem {i x} hx := by
    rw [← sum_coeff_single x, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    change scale χ (mapRingHom M f (single m _)) ∈ _
    rw [mapRingHom_single, scale_single]
    have he : d m = i := hx m hm
    rw [← he]
    exact single_mem_gradeBy d _ _

theorem gradedMap_single (f : R →+* S) (χ : Multiplicative M →* Sˣ) (m : M) (r : R) :
    gradedMap d f χ (single m r) = single m (f r * χ (.ofAdd m)) := by
  change scale χ (mapRingHom M f (single m r)) = _
  rw [mapRingHom_single, scale_single]

theorem irrelevant_le (f : R →+* S) (χ : Multiplicative M →* Sˣ) :
    HomogeneousIdeal.irrelevant (grades d S) ≤
      (HomogeneousIdeal.irrelevant (grades d R)).map (gradedMap d f χ) := by
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro i hi x hx
  change x ∈ grades d S i at hx
  change x ∈ Ideal.map (gradedMap d f χ) (HomogeneousIdeal.irrelevant (grades d R)).toIdeal
  rw [← sum_coeff_single x, Finsupp.sum]
  refine Ideal.sum_mem _ fun m hm ↦ ?_
  have h : 0 < d m := (show d m = i from hx m hm).symm ▸ hi
  have hv : gradedMap d f χ (single m 1) ∈ Ideal.map (gradedMap d f χ)
      (HomogeneousIdeal.irrelevant (grades d R)).toIdeal :=
    Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem (grades d R) h
      (single_mem_gradeBy d m 1))
  have hp := Ideal.mul_mem_left _ (single (0 : M) (x.coeff m * (↑(χ (.ofAdd m))⁻¹ : S))) hv
  simpa only [gradedMap_single, map_one, one_mul, single_mul_single, zero_add,
    mul_assoc, Units.inv_mul, mul_one] using hp

/-- Scheme map associated with the twisted coefficient change. -/
def projMap (f : R →+* S) (χ : Multiplicative M →* Sˣ) :
    Proj (grades d S) ⟶ Proj (grades d R) :=
  Proj.map (gradedMap d f χ) (irrelevant_le d f χ)

theorem gradedMap_id (R : Type u) [CommRing R] :
    gradedMap d (RingHom.id R) 1 = GradedRingHom.id (grades d R) := by
  apply GradedRingHom.ext
  intro x
  rw [← sum_coeff_single x, Finsupp.sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [gradedMap_single, GradedRingHom.id_apply, RingHom.id_apply, MonoidHom.one_apply,
      Units.val_one, mul_one]

def transport (g : S →+* U) (χ : Multiplicative M →* Sˣ) : Multiplicative M →* Uˣ :=
  (Units.map g.toMonoidHom).comp χ

theorem gradedMap_comp (f : R →+* S) (g : S →+* U)
    (χ : Multiplicative M →* Sˣ) (ψ : Multiplicative M →* Uˣ) :
    (gradedMap d g ψ).comp (gradedMap d f χ) =
      gradedMap d (g.comp f) (transport g χ * ψ) := by
  apply GradedRingHom.ext
  intro x
  rw [← sum_coeff_single x, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [GradedRingHom.comp_apply, gradedMap_single, gradedMap_single, gradedMap_single,
    MonoidHom.mul_apply, Units.val_mul, RingHom.comp_apply, map_mul g, mul_assoc]
  rfl

theorem projMap_id (R : Type u) [CommRing R] :
    projMap d (RingHom.id R) 1 = 𝟙 _ := by
  unfold projMap
  convert! (Proj.map_id (𝒜 := grades d R)) using 1
  congr 1
  exact gradedMap_id d R

theorem projMap_comp (f : R →+* S) (g : S →+* U)
    (χ : Multiplicative M →* Sˣ) (ψ : Multiplicative M →* Uˣ) :
    projMap d g ψ ≫ projMap d f χ = projMap d (g.comp f) (transport g χ * ψ) := by
  unfold projMap
  rw [← Proj.map_comp]
  congr 1
  exact gradedMap_comp d f g χ ψ

/-- An action over arbitrary coefficient rings, by actual scheme maps. -/
abbrev act (χ : Multiplicative M →* Rˣ) := projMap d (RingHom.id R) χ

theorem act_mul (χ ψ : Multiplicative M →* Rˣ) :
    act d χ ≫ act d ψ = act d (χ * ψ) := by
  unfold act
  rw [projMap_comp, mul_comm χ ψ]
  rfl

theorem act_one (R : Type u) [CommRing R] : act d (1 : Multiplicative M →* Rˣ) = 𝟙 _ :=
  projMap_id d R

/-- The inverse character gives the inverse scheme morphism. -/
def automorphism (χ : Multiplicative M →* Rˣ) : Proj (grades d R) ≅ Proj (grades d R) where
  hom := act d χ
  inv := act d χ⁻¹
  hom_inv_id := by rw [act_mul, mul_inv_cancel χ, act_one]
  inv_hom_id := by rw [act_mul, inv_mul_cancel χ, act_one]

/-- Naturality with respect to every coefficient ring map. -/
theorem act_natural (f : R →+* S) (χ : Multiplicative M →* Rˣ) :
    act d (transport f χ) ≫ projMap d f 1 = projMap d f 1 ≫ act d χ := by
  unfold act
  rw [projMap_comp, projMap_comp, mul_one (transport f χ)]
  have ht : transport (RingHom.id S) (1 : Multiplicative M →* Sˣ) = 1 := rfl
  rw [ht, one_mul (transport f χ)]
  rfl

theorem preimage_monomial (f : R →+* S) (χ : Multiplicative M →* Sˣ) (m : M) :
    projMap d f χ ⁻¹ᵁ Proj.basicOpen (grades d R) (single m 1) =
      Proj.basicOpen (grades d S) (single m 1) := by
  rw [projMap, Proj.map_preimage_basicOpen, gradedMap_single, map_one, one_mul]
  apply le_antisymm
  · apply Proj.basicOpen_mono
    exact ⟨single 0 (χ (.ofAdd m) : S), by rw [single_mul_single, add_zero, one_mul]⟩
  · apply Proj.basicOpen_mono
    exact ⟨single 0 (↑(χ (.ofAdd m))⁻¹ : S), by rw [single_mul_single, add_zero, Units.mul_inv]⟩

variable {L : Type u} [AddCommGroup L] (w : M →+ L)

/-- Universal character of the split torus with character group L,
pulled back along the weight map. -/
def universal (R : Type u) [CommRing R] : Multiplicative M →* (AddMonoidAlgebra R L)ˣ :=
  (AddMonoidAlgebra.of R L).toHomUnits.comp w.toMultiplicative

theorem universal_single (R : Type u) [CommRing R] (m : M) :
    (universal w R (.ofAdd m) : AddMonoidAlgebra R L) = single (w m) 1 := rfl

/-- The morphism out of the universal family. -/
abbrev actionMap (R : Type u) [CommRing R] :=
  projMap d (algebraMap R (AddMonoidAlgebra R L)) (universal w R)

theorem universal_specialization (R : Type u) [CommRing R] (f : AddMonoidAlgebra R L →+* S) :
    projMap d f 1 ≫ actionMap d w R =
      projMap d (f.comp (algebraMap R (AddMonoidAlgebra R L))) (transport f (universal w R)) := by
  rw [actionMap, projMap_comp, mul_one (transport f (universal w R))]

end HodgeConjecture.MonomialAction

end
