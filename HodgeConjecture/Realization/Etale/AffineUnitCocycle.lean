module

public import HodgeConjecture.Realization.Etale.FirstCohomology
public import HodgeConjecture.Realization.Etale.LineClutch
public import HodgeConjecture.Realization.Etale.UnitDescentUFD

/-!
# Affine unit cocycles

Evaluate the sheaf cocycle on affine test schemes. Under the affine
pullback isomorphism the two faces insert a unit into opposite factors
of the tensor product. Faithfully flat descent over a UFD then supplies
a section whose coboundary is the original cocycle.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleLine

open AlgebraicGeometry CategoryTheory Opposite EtaleCohomology EtaleTate CategoryTheory.Limits
open scoped TensorProduct

section
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T]

local notation "π" => Spec.map (CommRingCat.ofHom (algebraMap R S))

private abbrev testMap (u : S →ₐ[R] T) := Spec.map (CommRingCat.ofHom u.toRingHom)

private theorem testMap_over (u : S →ₐ[R] T) :
    testMap u ≫ π = Spec.map (CommRingCat.ofHom (algebraMap R T)) := by
  unfold testMap
  rw [← Spec.map_comp]
  congr 1
  ext x
  exact u.commutes x

private theorem testPair (u v : S →ₐ[R] T) (h : testMap u ≫ π = testMap v ≫ π) :
    pullback.lift (testMap u) (testMap v) h =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.lift u v (fun _ _ ↦ Commute.all _ _)).toRingHom) ≫
        (pullbackSpecIso R S S).inv := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp]
    unfold testMap
    congr 1
    ext x
    change u x = Algebra.TensorProduct.lift u v (fun _ _ ↦ Commute.all _ _) (x ⊗ₜ[R] 1)
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  · rw [pullback.lift_snd, Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp]
    unfold testMap
    congr 1
    ext x
    change v x = Algebra.TensorProduct.lift u v (fun _ _ ↦ Commute.all _ _) (1 ⊗ₜ[R] x)
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]

private def tensorUnit (c : bigUnits.obj.obj (op (pullback π π))) : (S ⊗[R] S)ˣ :=
  (affineUnits (.of (S ⊗[R] S)) (bigUnits.obj.map (pullbackSpecIso R S S).inv.op c)).toMul

private theorem testPair_value (c : bigUnits.obj.obj (op (pullback π π)))
    (u v : S →ₐ[R] T) (h : testMap u ≫ π = testMap v ≫ π) :
    (affineUnits (.of T)
      (bigUnits.obj.map (pullback.lift (testMap u) (testMap v) h).op c)).toMul.val =
        Algebra.TensorProduct.lift u v (fun _ _ ↦ Commute.all _ _) (tensorUnit c).val := by
  rw [testPair, op_comp, Functor.map_comp, AddCommGrpCat.comp_apply]
  exact affineUnits_specMap _ _

end

/-- Every unit cocycle on a single faithfully flat affine cover of a UFD
is the coboundary of a unit on the covering scheme. -/
theorem cechOneTrivial_of_ufd (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] [IsDomain R] [UniqueFactorizationMonoid R] :
    CechOneTrivial bigUnits (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  intro c hc
  obtain ⟨s, hs⟩ := UnitDescent.exists_unit_of_cocycle_ufd (tensorUnit c) (by
    intro T _ _ u v w
    have e := congrArg
      (fun z : bigUnits.obj.obj (op (Spec (.of T))) ↦ (affineUnits (.of T) z).toMul.val)
      (hc _ (testMap u) (testMap v) (testMap w)
        ((testMap_over u).trans (testMap_over v).symm)
        ((testMap_over v).trans (testMap_over w).symm))
    simp only [map_add, toMul_add, Units.val_mul] at e
    erw [testPair_value c u v, testPair_value c v w, testPair_value c u w] at e
    exact e)
  let b := (affineUnits (.of S)).symm (Additive.ofMul s)
  refine ⟨b, ?_⟩
  rw [eq_sub_iff_add_eq]
  apply (bigUnits.obj.mapIso (pullbackSpecIso R S S).symm.op).addCommGroupIsoToAddEquiv.injective
  change bigUnits.obj.map (pullbackSpecIso R S S).inv.op _ =
    bigUnits.obj.map (pullbackSpecIso R S S).inv.op _
  apply (affineUnits (.of (S ⊗[R] S))).injective
  apply Additive.toMul.injective
  apply Units.ext
  rw [map_add, map_add, toMul_add, Units.val_mul, ← AddCommGrpCat.comp_apply,
    ← Functor.map_comp, ← op_comp, pullbackSpecIso_inv_fst, affineUnits_specMap,
    ← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← op_comp,
    pullbackSpecIso_inv_snd, affineUnits_specMap]
  rw [show affineUnits (.of S) b = Additive.ofMul s from AddEquiv.apply_symm_apply _ _]
  exact hs

/-- The specialization to principal ideal domains. -/
theorem cechOneTrivial_of_pid (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] [IsDomain R] [IsPrincipalIdealRing R] :
    CechOneTrivial bigUnits (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  cechOneTrivial_of_ufd R S

end HodgeConjecture.EtaleLine
