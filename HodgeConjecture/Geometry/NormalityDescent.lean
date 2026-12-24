module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Integral closedness descends along inclusions reflecting divisibility
-/

@[expose] public section

set_option autoImplicit false

namespace HodgeConjecture.MonomialNormality

/-- An injective ring homomorphism reflecting divisibility descends
integral closedness from its target. -/
theorem of_dvd {R S : Type*} [CommRing R] [CommRing S] [IsDomain S] [IsIntegrallyClosed S]
    (f : R →+* S) (hi : Function.Injective f)
    (hd : ∀ a b : R, f a ∣ f b → a ∣ b) : IsIntegrallyClosed R := by
  let _ : IsDomain R := hi.isDomain f
  let g := (algebraMap S (FractionRing S)).comp f
  have hg : Function.Injective g := (IsFractionRing.injective _ _).comp hi
  let F : FractionRing R →+* FractionRing S := IsFractionRing.lift hg
  have hF (x : R) : F (algebraMap R (FractionRing R) x) = algebraMap S (FractionRing S) (f x) :=
    IsFractionRing.lift_algebraMap hg x
  apply (isIntegrallyClosed_iff (FractionRing R)).mpr
  intro z hz
  have hz' : IsIntegral S (F z) :=
    hz.map_of_comp_eq f F (RingHom.ext fun x ↦ (hF x).symm)
  obtain ⟨w,hw⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hz'
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective R z
  have hb' : algebraMap R (FractionRing R) b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hdv : f b ∣ f a := by
    refine ⟨w, IsFractionRing.injective S (FractionRing S) ?_⟩
    rw [map_mul, hw, ← hF, ← hF, ← map_mul, mul_div_cancel₀ _ hb']
  obtain ⟨c,rfl⟩ := hd _ _ hdv
  exact ⟨c, by rw [map_mul, mul_div_cancel_left₀ _ hb']⟩

end HodgeConjecture.MonomialNormality

end
