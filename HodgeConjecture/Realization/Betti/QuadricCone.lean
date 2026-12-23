module

public import HodgeConjecture.Geometry.QuadricProjectiveSpace
public import HodgeConjecture.Geometry.QuadricContraction
public import HodgeConjecture.Geometry.SegreContinuous
public import HodgeConjecture.Realization.Betti.PinchDescent
public import HodgeConjecture.Realization.Betti.QuadricGraphNeighborhood
public import HodgeConjecture.Realization.Betti.QuadricMonodromy

/-!
# The singular projective quadric as a quotient of the Segre product

The contraction descends continuously through the two projective coordinates.
Its only nonsingleton fiber is the graph of conjugation. The induced continuous
bijection from the compact quotient to the Hausdorff cone is a homeomorphism.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.QuadricCone

open CategoryTheory ProjectiveLineComplexPoints ProjectiveLineProductBetti
open ProjectiveLineProductFiberSupportedClass (firstMap secondMap)
open ProjectiveLineProductGraph (graph)
open ProjectiveLineConjugation (pointMap)
open QuadricRulings QuadricContraction QuadricProjectiveSpace QuadricVanishingSphere
open QuadricMonodromy (coordinates coordinates_apply)
open QuadricGraphNeighborhood (A)
open PinchDescent

/-- Projective points on the fiber, with the topology of Hermitian projections. -/
abbrev Fiber (t : ℂ) :=
  {x : Target // ∃ v : Space, v ∈ quadric t ∧ v ≠ 0 ∧ proj v = x}

private theorem continuous_cone_chart :
    Continuous (fun z : Unit × Point × Point ↦ proj (cone z.2.1 z.2.2)) := by
  have hn (p q : Point) (c : ℂ) (hc : c ≠ 0) : contract p (c • segre p q) ≠ 0 := by
    rw [contract_smul]
    exact smul_ne_zero hc (cone_ne_zero p q)
  apply SegreContinuous.descend (f := fun (_ : Unit) p M ↦ proj (contract p M))
  · intro _ p q c hc
    exact (proj_eq_iff (hn p q c hc) (cone_ne_zero p q)).mpr
      ⟨c, hc, contract_smul _ _ _⟩
  · intro g p q c hc
    exact ContinuousAt.comp (f := fun z : Unit × Point × Mat ↦ contract z.2.1 z.2.2)
      (g := proj) (x := (g, p, c • segre p q)) (continuousAt_proj (hn p q c hc))
      (continuous_contract.comp (continuous_snd (X := Unit))).continuousAt

private theorem continuous_in_coordinates (f : Point → Point → Target)
    (hf : Continuous (fun z : Unit × Point × Point ↦ f z.2.1 z.2.2)) :
    Continuous (fun x : ProductSpace ↦ f (firstMap x) (secondMap x)) :=
  hf.comp ((continuous_const (y := ())).prodMk coordinates.continuous)

theorem continuous_proj_cone :
    Continuous (fun x : ProductSpace ↦ proj (cone (firstMap x) (secondMap x))) :=
  continuous_in_coordinates (fun p q ↦ proj (cone p q)) continuous_cone_chart

/-- Contraction of the actual product of projective lines onto the central fiber. -/
def coneMap : ProductSpace ⟶ TopCat.of (Fiber 0) :=
  TopCat.ofHom ⟨fun x ↦ ⟨proj (cone (firstMap x) (secondMap x)),
    ⟨_, cone_mem _ _, cone_ne_zero _ _, rfl⟩⟩, continuous_proj_cone.subtype_mk _⟩

theorem coneMap_val (x : ProductSpace) :
    (coneMap x).val = proj (cone (firstMap x) (secondMap x)) := rfl

theorem coneMap_surjective : Function.Surjective coneMap := by
  rintro ⟨_, v, hv, hn, rfl⟩
  obtain ⟨p, q, c, hc, he⟩ := cone_surjective hv hn
  have hpq := coordinates.apply_symm_apply (p, q)
  rw [coordinates_apply, Prod.mk.injEq] at hpq
  refine ⟨coordinates.symm (p, q), Subtype.ext ?_⟩
  rw [coneMap_val, hpq.1, hpq.2]
  exact ((proj_eq_iff hn (cone_ne_zero p q)).mpr ⟨c, hc, he⟩).symm

theorem mem_A_iff (x : ProductSpace) :
    x ∈ A ↔ secondMap x = pointMap (firstMap x) := by
  have hg (p : Point) : coordinates (graph pointMap p) = (p, pointMap p) :=
    QuadricGraphNeighborhood.coordinates_graph p
  constructor
  · rintro ⟨p, rfl⟩
    have h := hg p
    rw [coordinates_apply, Prod.mk.injEq] at h
    rw [h.1, h.2]
  · intro h
    refine ⟨firstMap x, coordinates.injective ?_⟩
    rw [hg, coordinates_apply x, h]

/-- Precisely the graph is collapsed to a single point. -/
theorem coneMap_fibers (x y : ProductSpace) :
    coneMap x = coneMap y ↔ x = y ∨ x ∈ A ∧ y ∈ A := by
  rw [← Subtype.val_inj, coneMap_val, coneMap_val,
    proj_eq_iff (cone_ne_zero _ _) (cone_ne_zero _ _), cone_eq_iff, mem_A_iff, mem_A_iff]
  rw [← Prod.mk.injEq, ← coordinates_apply, ← coordinates_apply, coordinates.injective.eq_iff]

/-- The quotient collapsing the graph is homeomorphic to the projective quadric cone. -/
def coneHomeomorph : Pinch A ≃ₜ Fiber 0 := by
  letI : CompactSpace ProductSpace := coordinates.symm.compactSpace
  let f : Pinch A → Fiber 0 := Quotient.lift coneMap (fun x y h ↦ (coneMap_fibers x y).mpr h)
  have hf : Function.Bijective f := by
    constructor
    · intro x y
      obtain ⟨x, rfl⟩ := (pinch_isQuotientMap A).surjective x
      obtain ⟨y, rfl⟩ := (pinch_isQuotientMap A).surjective y
      exact fun h ↦ (pinch_eq_iff A x y).mpr ((coneMap_fibers x y).mp h)
    · intro y
      obtain ⟨x, rfl⟩ := coneMap_surjective y
      exact ⟨pinch A x, rfl⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    ((pinch_isQuotientMap A).continuous_iff.mpr coneMap.hom.continuous)

theorem coneHomeomorph_pinch (x : ProductSpace) :
    coneHomeomorph (pinch A x) = coneMap x := rfl

end HodgeConjecture.QuadricCone

end
