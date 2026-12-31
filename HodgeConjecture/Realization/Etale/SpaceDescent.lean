module

public import HodgeConjecture.Geometry.ComplexParameter
public import HodgeConjecture.Geometry.ConjugateSlices
public import HodgeConjecture.Realization.Etale.PlaneScaling

/-!
# Descent of a translated contraction along the field extension

The positive-degree group on complex affine three-space is a retract
of the cokernel of a single scalar-extension map on affine four-space.
The two lifts agree over the algebraic numbers. Their difference on
cohomology therefore kills descended classes and recovers the input of
the translated contraction. Only this one pullback family needs to descend.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleRuling

open AlgebraicGeometry CategoryTheory EtaleCohomology EtaleTate
open AffinePlaneContraction (space)
open ComplexParameter (base)
open ConjugateSlices (contract lift lift_projection lift_contract_left lift_contract_right)
open AffineSpaceBaseChange (affine projection)

variable (ℓ : ℕ) [Fact ℓ.Prime] (d n : ℕ)

/-- Pullback along the base change of affine four-space from the algebraic numbers. -/
def fieldPull : smallH ℓ d (affine base) n →+ smallH ℓ d (affine ℂ) n :=
  smallPull ℓ d n (projection (algebraMap base ℂ))

/-- The difference of restrictions to the two lifts of the same slice. -/
def sliceDifference (σ : ℂ →+* ℂ) (t : ℂ) :
    smallH ℓ d (affine ℂ) n →+ smallH ℓ d space n :=
  smallPull ℓ d n (lift (RingHom.id ℂ) (σ t) t) - smallPull ℓ d n (lift σ (σ t) t)

theorem fieldPull_le_ker (σ : ℂ →+* ℂ) (t : ℂ)
    (hσ : σ.comp (algebraMap base ℂ) = algebraMap base ℂ) :
    (fieldPull ℓ d n).range ≤ (sliceDifference ℓ d n σ t).ker := by
  rintro _ ⟨x, rfl⟩
  rw [AddMonoidHom.mem_ker, fieldPull, sliceDifference, AddMonoidHom.sub_apply,
    smallPull_comp, smallPull_comp, lift_projection _ σ hσ, sub_self]

theorem sliceDifference_contract (σ : ℂ →+* ℂ) (t : ℂ) (ht : σ t ≠ t)
    (x : smallH ℓ (d + 1) space n) :
    sliceDifference ℓ (d + 1) n σ t (smallPull ℓ (d + 1) n (contract t) x) = x := by
  rw [sliceDifference, AddMonoidHom.sub_apply, smallPull_comp, smallPull_comp,
    lift_contract_left _ _ ht, smallPull_id, lift_contract_right, ← smallPull_comp]
  have hpt : Subsingleton (smallH ℓ (d + 1) (Spec (.of ℂ)) n) := by
    have : Subsingleton ((tower ℓ (d + 1) (Spec (.of ℂ))).obj n) :=
      point_subsingleton ℂ (mu ℓ n) d
    exact (stageEquiv ℓ (d + 1) _ n).surjective.subsingleton
  rw [hpt.elim (smallPull ℓ (d + 1) n (ConjugateSlices.origin σ) x) 0, map_zero, sub_zero]

/-- For a moved parameter, descent of the pulled-back class detects zero. -/
theorem contract_mem_range_iff (σ : ℂ →+* ℂ) (t : ℂ)
    (hσ : σ.comp (algebraMap base ℂ) = algebraMap base ℂ) (ht : σ t ≠ t)
    (x : smallH ℓ (d + 1) space n) :
    smallPull ℓ (d + 1) n (contract t) x ∈ (fieldPull ℓ (d + 1) n).range ↔ x = 0 := by
  constructor
  · intro h
    exact (sliceDifference_contract ℓ d n σ t ht x).symm.trans
      (fieldPull_le_ker ℓ (d + 1) n σ t hσ h)
  · rintro rfl
    rw [map_zero]
    exact AddSubgroup.zero_mem _

/-- An additive retraction exhibits a direct summand. -/
def IsAdditiveRetract (A B : Type*) [AddCommGroup A] [AddCommGroup B] : Prop :=
  ∃ i : A →+ B, ∃ r : B →+ A, Function.LeftInverse r i

private theorem retract_quotient {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (H : AddSubgroup B) (i : A →+ B) (r : B →+ A)
    (h : H ≤ r.ker) (hi : Function.LeftInverse r i) : IsAdditiveRetract A (B ⧸ H) :=
  ⟨(QuotientAddGroup.mk' H).comp i, QuotientAddGroup.lift H r h, hi⟩

/-- Three-space is a retract of the scalar-extension cokernel in positive degree. -/
theorem space_retract_field_quotient :
    IsAdditiveRetract (smallH ℓ (d + 1) space n)
      (smallH ℓ (d + 1) (affine ℂ) n ⧸ (fieldPull ℓ (d + 1) n).range) := by
  obtain ⟨σ, t, hσ, ht⟩ := ComplexParameter.exists_move
  exact retract_quotient (fieldPull ℓ (d + 1) n).range (smallPull ℓ (d + 1) n (contract t))
    (sliceDifference ℓ (d + 1) n σ t) (fieldPull_le_ker ℓ (d + 1) n σ t hσ)
    (sliceDifference_contract ℓ d n σ t ht)

theorem space_countable_of_field_quotient
    (h : Countable (smallH ℓ (d + 1) (affine ℂ) n ⧸ (fieldPull ℓ (d + 1) n).range)) :
    Countable (smallH ℓ (d + 1) space n) := by
  obtain ⟨_, _, hri⟩ := space_retract_field_quotient ℓ d n
  exact hri.injective.countable

/-- Only surjectivity in the stated degree and at the stated level is used. -/
theorem space_subsingleton_of_fieldPull (h : Function.Surjective (fieldPull ℓ (d + 1) n)) :
    Subsingleton (smallH ℓ (d + 1) space n) := by
  obtain ⟨σ, t, hσ, ht⟩ := ComplexParameter.exists_move
  apply subsingleton_of_forall_eq 0
  intro x
  exact (contract_mem_range_iff ℓ d n σ t hσ ht x).mp (h _)

/-- The precise countability input of the affine plane argument. -/
theorem space_countable_of_fieldPull (h : Function.Surjective (fieldPull ℓ 2 1)) :
    Countable (smallH ℓ 2 space 1) := by
  have := space_subsingleton_of_fieldPull ℓ 1 1 h
  infer_instance

/-- Specialize invariance under extension of separably closed fields.
This is the ordinary roots-of-unity version of Stacks 0F0B(1) as a
hypothesis. The projection, the pullback square, both fields and the
invertibility of the coefficient order are supplied here. -/
theorem fieldPull_surjective_of_invariance
    (invariance : ∀ {k K : Type} [Field k] [Field K] [Algebra k K]
      [IsSepClosed k] [IsSepClosed K], IsUnit ((ℓ : k) ^ n) →
      ∀ {X XK : Scheme.{0}} (f : X ⟶ Spec (.of k)) [QuasiCompact f] [QuasiSeparated f]
        (p : XK ⟶ X) (fK : XK ⟶ Spec (.of K)),
        IsPullback p fK f (Spec.map (CommRingCat.ofHom (algebraMap k K))) →
        Function.Bijective (smallPull ℓ d n p)) :
    Function.Surjective (fieldPull ℓ d n) := by
  have hl : (ℓ : base) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  have := ComplexParameter.base_isSepClosed
  exact (invariance (k := base) (K := ℂ) (isUnit_iff_ne_zero.mpr (pow_ne_zero n hl))
    (AffineSpaceBaseChange.structureMap base) (projection (algebraMap base ℂ))
    (AffineSpaceBaseChange.structureMap ℂ)
    (AffineSpaceBaseChange.isPullback (algebraMap base ℂ))).surjective

end HodgeConjecture.EtaleRuling
