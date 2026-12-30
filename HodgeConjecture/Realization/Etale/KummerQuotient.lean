module

public import HodgeConjecture.Realization.Etale.KummerRestriction

/-!
# Kummer coefficients on the absolute big site

Quotient the units by the roots of unity before mapping back to units by
the power map. This gives a short exact sequence on the entire big site.
On restriction to any complex scheme the power map is locally surjective,
so the quotient identifies with the target of the usual Kummer sequence.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleTate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits EtaleCohomology

variable (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)

/-- The absolute sequence has the sheaf quotient as its third term. -/
def bigKummer : ShortComplex SiteSheaf :=
  ShortComplex.cokernelSequence (muToUnits ℓ n)

theorem bigKummer_exact : (bigKummer ℓ n).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact (muToUnits ℓ n))
    ((presheafToSheaf Scheme.etaleTopology Ab.{1}).map_mono (rootsInclusion (ℓ ^ n)))
    (inferInstanceAs (Epi (cokernel.π (muToUnits ℓ n))))

/-- The inclusion of the image of the power map in the units. -/
def quotientToUnits : (bigKummer ℓ n).X₃ ⟶ bigUnits :=
  let S := (kummerPresheaf (ℓ ^ n)).map (presheafToSheaf Scheme.etaleTopology Ab.{1})
  cokernel.desc S.f S.g S.zero

instance quotientToUnits_mono : Mono (quotientToUnits ℓ n) :=
  ((kummerPresheaf_exact (ℓ ^ n)).map
    (presheafToSheaf Scheme.etaleTopology Ab.{1})).mono_cokernelDesc

theorem bigKummer_g_quotientToUnits :
    (bigKummer ℓ n).g ≫ quotientToUnits ℓ n =
      (presheafToSheaf Scheme.etaleTopology Ab.{1}).map (kummerPresheaf (ℓ ^ n)).g :=
  cokernel.π_desc _ _ _

/-- Comparison of the absolute quotient sequence with the small-site sequence. -/
def restrictBigKummer (X : Scheme.{0}) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    (bigKummer ℓ n).map (restrictSmall X) ⟶ kummerSequence X (ℓ ^ n) :=
  ShortComplex.homMk (restrictMuIso ℓ n X).hom (restrictUnitsIso X).hom
    ((restrictSmall X).map (quotientToUnits ℓ n) ≫ (restrictUnitsIso X).hom)
    (restrict_muToUnits ℓ n X).symm (by
      change _ = (restrictSmall X).map (bigKummer ℓ n).g ≫ _
      rw [← Category.assoc, ← Functor.map_comp, bigKummer_g_quotientToUnits]
      exact ((restrictSheafifyIso X).hom.naturality (kummerPresheaf (ℓ ^ n)).g).symm)

/-- Over a complex scheme the image of the power map is the entire unit sheaf. -/
theorem restrict_quotientToUnits {X : Scheme.{0}} (p : X ⟶ Spec (.of ℂ))
    (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    IsIso ((restrictSmall X).map (quotientToUnits ℓ n)) := by
  have : Epi (kummerSequence X (ℓ ^ n)).g :=
    (kummerSequence_exact p (ℓ ^ n) (pow_pos (Fact.out : ℓ.Prime).pos n)).epi_g
  have : IsIso (restrictBigKummer X ℓ n).τ₂ := inferInstanceAs (IsIso (restrictUnitsIso X).hom)
  have hs : Epi ((restrictSmall X).map (quotientToUnits ℓ n) ≫ (restrictUnitsIso X).hom) :=
    epi_of_epi_fac (restrictBigKummer X ℓ n).comm₂₃.symm
  have : Epi ((restrictSmall X).map (quotientToUnits ℓ n)) :=
    (epi_comp_iff_of_isIso _ (restrictUnitsIso X).hom).mp hs
  exact isIso_of_mono_of_epi _

end HodgeConjecture.EtaleTate
