module

public import HodgeConjecture.Realization.Etale.ProductCover
public import HodgeConjecture.Realization.Etale.LaurentUnits
public import Mathlib.RingTheory.PolynomialAlgebra

/-!
# Affine overlaps in the product cover

The twofold torus is open in the integral cylinder. Every unit on
the cylinder is a Laurent monomial times a constant.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleRuling

open AlgebraicGeometry CategoryTheory Opposite EtaleCohomology CategoryTheory.Limits
open EtaleLine

abbrev cylinder := pullback pG pA
abbrev twoTorus := pullback pG pG
abbrev plane := pullback pA pA

/-- Polynomial coordinates on the product with an affine line. -/
def polynomialIso (R : Type) [CommRing R] [Algebra ℂ R] :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) pA ≅
      Spec (.of (Polynomial R)) :=
  pullbackSpecIso ℂ R (Polynomial ℂ) ≪≫
    Scheme.Spec.mapIso (polyEquivTensor ℂ R).toRingEquiv.toCommRingCatIso.op

def cylinderIso : cylinder ≅ Spec (.of (Polynomial Laurent)) := by
  unfold cylinder
  rw [pG_eq]
  exact polynomialIso Laurent

def planeIso : plane ≅ Spec (.of (Polynomial (Polynomial ℂ))) :=
  polynomialIso (Polynomial ℂ)

abbrev torusPoint : pt ⟶ twoTorus :=
  pullback.lift oneG oneG rfl

theorem torusIntegral : IsIntegral twoTorus := by
  have : Nonempty twoTorus := ⟨torusPoint default⟩
  let i := fromX pG ≫ cylinderIso.hom
  have : IsOpenImmersion i := by
    unfold i fromX baseMap
    infer_instance
  exact isIntegral_of_isOpenImmersion i

theorem polynomial_unit {R : Type} [CommRing R] [IsDomain R] (u : (Polynomial R)ˣ) :
    ∃ a : Rˣ, u.val = Polynomial.C a.val := by
  obtain ⟨a, ha, h⟩ := Polynomial.isUnit_iff.mp u.isUnit
  exact ⟨ha.unit, h.symm⟩

theorem cylinder_representative (m : ℕ) (hm : 0 < m) (u : (Polynomial Laurent)ˣ) :
    ∃ (k : Fin m) (y : (Polynomial Laurent)ˣ), u.val =
      Polynomial.C (LaurentPolynomial.T (k.val : ℤ)) * y.val ^ m := by
  obtain ⟨a, ha⟩ := polynomial_unit u
  obtain ⟨k, y, hy⟩ := laurent_representative m hm a
  refine ⟨k, Units.map Polynomial.C.toMonoidHom y, ?_⟩
  rw [ha, hy, map_mul, map_pow]
  rfl

theorem chart_power (m : ℕ) (hm : 0 < m) (u : (Polynomial ℂ)ˣ) :
    ∃ y : (Polynomial ℂ)ˣ, u = y ^ m := by
  obtain ⟨a, ha⟩ := polynomial_unit u
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : ℂ) hm
  have hu : IsUnit z := (isUnit_pow_iff hm.ne').mp (hz.symm ▸ a.isUnit)
  refine ⟨(hu.map Polynomial.C).unit, Units.ext ?_⟩
  change u.val = Polynomial.C z ^ m
  rw [ha, ← map_pow, hz]

end HodgeConjecture.EtaleRuling
