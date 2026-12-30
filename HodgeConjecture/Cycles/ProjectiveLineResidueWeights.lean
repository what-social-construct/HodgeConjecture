module

public import HodgeConjecture.Cycles.ProjectiveLinePrincipalDegreeZero
public import HodgeConjecture.Cycles.FiberResidueField
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

/-!
# Residue degrees of divisor points on the projective line

The affine residue field of a maximal ideal is the quotient by that ideal.
Transporting the structural action of the base field through this comparison
identifies the degree at a finite point with the degree of its polynomial.
The same computation in the second chart gives weight one at infinity.
-/

set_option autoImplicit false

namespace HodgeConjecture.ProjectiveLineCycles

open AlgebraicGeometry CategoryTheory SchemeCycles
open SchemeCycles.ProjectiveLineDegree

noncomputable section

universe u

variable (k : Type u) [Field k]

private theorem residueFieldDegree_affine (A : Type u) [CommRing A] [Algebra k A]
    (x : Spec (.of A)) [x.asIdeal.IsMaximal] :
    residueFieldDegree (Spec.map (CommRingCat.ofHom (algebraMap k A))) x =
      Module.finrank k (A ⧸ x.asIdeal) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap k A))
  let := residueFieldBaseAlgebra k f x
  refine (f.residueDegree_eq_finrank x).trans ?_
  symm
  let e := RingEquiv.ofBijective _ x.asIdeal.bijective_algebraMap_quotient_residueField
  let i := Scheme.Spec.residueFieldIso (.of A) x
  apply Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl k)
    (e.trans i.symm.commRingCatIsoToRingEquiv)
  change (CommRingCat.ofHom (residueFieldBaseMap k f x)).hom =
    (CommRingCat.ofHom (algebraMap k A) ≫
      CommRingCat.ofHom (algebraMap A x.asIdeal.ResidueField) ≫ i.inv).hom
  apply CommRingCat.hom_ext_iff.mp
  apply Spec.map_injective
  rw [specMap_residueFieldBaseMap, Spec.map_comp, Spec.map_comp,
    Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]

private theorem residueFieldDegree_affineLine [DecidableEq k]
    {p : Polynomial k} (hp : Irreducible p) :
    residueFieldDegree (projectiveLineAffineStructureMorphism k)
      (irreduciblePoint (.of (Polynomial k)) hp) = p.natDegree := by
  have := irreduciblePoint_isMaximal (.of (Polynomial k)) hp
  exact (residueFieldDegree_affine k (Polynomial k)
    (irreduciblePoint (.of (Polynomial k)) hp)).trans finrank_quotient_span_eq_natDegree

/-- The residue weight of a finite divisor point is the degree of its monic generator. -/
theorem residueFieldDegree_finiteDivisorPoint (p : MonicIrreducibles k) :
    residueFieldDegree (projectiveLine k ↘ Spec (.of k))
      (chartDivisorPointEmbedding k ((polynomialDivisorPointEquiv k).symm p)).val =
        p.val.natDegree := by
  classical
  rw [chartDivisorPointEmbedding_val, polynomialDivisorPointEquiv_symm,
    ← residueFieldDegree_comp_of_source_surjectiveOnStalks,
    projectiveLineXChart_comp_structureMorphism]
  exact residueFieldDegree_affineLine k p.property.2

/-- Infinity is the rational origin of the second affine chart. -/
theorem residueFieldDegree_infinityDivisorPoint :
    residueFieldDegree (projectiveLine k ↘ Spec (.of k)) (infinityDivisorPoint k).val = 1 := by
  classical
  rw [infinityDivisorPoint_val, projectiveLineInfinity,
    ← residueFieldDegree_comp_of_source_surjectiveOnStalks,
    projectiveLineYChart_comp_structureMorphism]
  exact (residueFieldDegree_affineLine k Polynomial.irreducible_X).trans Polynomial.natDegree_X

end

end HodgeConjecture.ProjectiveLineCycles
