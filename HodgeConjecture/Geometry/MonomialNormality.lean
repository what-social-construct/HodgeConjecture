module

public import HodgeConjecture.Geometry.NormalityDescent
public import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Normality of monomial rings via divisibility

If an additive monoid embeds in a finite power of ℕ and its image is
closed under differences that remain nonnegative, projection of monomials
back to the image is linear over the original ring. Hence divisibility
descends from the polynomial ring, as does integral closedness.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace HodgeConjecture.MonomialNormality

open AddMonoidAlgebra

variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] {k : Type*} [Field k]

private theorem comap_not_mem (f : M →+ N) (hi : Function.Injective f)
    {z : N} (hz : z ∉ Set.range f) (a : k) :
    comapDomain f hi (single z a) = 0 := by
  ext m
  have h : z ≠ f m := fun e ↦ hz ⟨m,e.symm⟩
  simp [Ne.symm h]

/-- On a difference-closed image, monomial projection is linear over
the embedded ring. -/
theorem comap_mul (f : M →+ N) (hi : Function.Injective f)
    (hd : ∀ (x y : M) (z : N), f x + z = f y → z ∈ Set.range f)
    (a : AddMonoidAlgebra k M) (b : AddMonoidAlgebra k N) :
    comapDomain f hi (mapDomain f a * b) = a * comapDomain f hi b := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => rw [mapDomain_zero, zero_mul, comapDomain_zero, zero_mul]
  | add _ _ h₁ h₂ => rw [mapDomain_add, add_mul, comapDomain_add, h₁, h₂, add_mul]
  | single m c =>
    rw [mapDomain_single]
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => rw [mul_zero, comapDomain_zero, mul_zero]
    | add _ _ h₁ h₂ => rw [mul_add, comapDomain_add, h₁, h₂, comapDomain_add, mul_add]
    | single z d =>
      rw [single_mul_single]
      by_cases hz : z ∈ Set.range f
      · obtain ⟨n,rfl⟩ := hz
        rw [← map_add, comapDomain_single_map, comapDomain_single_map, single_mul_single]
      · have hn : f m + z ∉ Set.range f := by
          rintro ⟨y,hy⟩
          exact hz (hd m y z hy.symm)
        rw [comap_not_mem f hi hn, comap_not_mem f hi hz, mul_zero]

/-- Monomial inclusions with difference-closed image reflect divisibility. -/
theorem dvd_of_map_dvd (f : M →+ N) (hi : Function.Injective f)
    (hd : ∀ (x y : M) (z : N), f x + z = f y → z ∈ Set.range f)
    (a b : AddMonoidAlgebra k M) (h : mapDomain f a ∣ mapDomain f b) : a ∣ b := by
  have ret : comapDomain f hi (mapDomain f b) = b := by
    clear h
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => rw [mapDomain_zero, comapDomain_zero]
    | add _ _ h₁ h₂ => rw [mapDomain_add, comapDomain_add, h₁, h₂]
    | single m c => rw [mapDomain_single, comapDomain_single_map]
  obtain ⟨c,hc⟩ := h
  exact ⟨comapDomain f hi c, ret.symm.trans <| by rw [hc, comap_mul f hi hd]⟩

/-- Integral closedness of a monoid algebra from a difference-closed
embedding in a finite free commutative monoid. -/
theorem isIntegrallyClosed (k : Type*) [Field k] {J : Type*} [Fintype J]
    (f : M →+ (J → ℕ)) (hi : Function.Injective f)
    (hd : ∀ (x y : M) (z : J → ℕ), f x + z = f y → z ∈ Set.range f) :
    IsIntegrallyClosed (AddMonoidAlgebra k M) := by
  let e : MvPolynomial J k ≃+* AddMonoidAlgebra k (J → ℕ) :=
    AddMonoidAlgebra.mapDomainRingEquiv k Finsupp.addEquivFunOnFinite
  let _ : IsDomain (AddMonoidAlgebra k (J → ℕ)) := e.symm.injective.isDomain e.symm.toRingHom
  let _ : IsIntegrallyClosed (AddMonoidAlgebra k (J → ℕ)) := IsIntegrallyClosed.of_equiv e
  exact of_dvd (mapDomainRingHom k f) (mapDomain_injective hi) (dvd_of_map_dvd f hi hd)

end HodgeConjecture.MonomialNormality

end
