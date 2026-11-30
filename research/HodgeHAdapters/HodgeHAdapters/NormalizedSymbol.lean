import HodgeHAdapters.Evaluation
import Lib.Cohomology.Hodge.DiagonalClass

/-!
# The scalar of the normalized Hodge diagonal in dimension zero

The symbol of an empty list has determinant one and empty exterior product
one. This computes the restriction of the upstream diagonal class to a
field-valued point where its local-symbol condition holds.
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian New.Variety
open scoped MonoidalCategory

namespace HodgeConjecture.HodgeAdapters

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k]
variable {B : CommAlg k} {X Y : CommAlg k ⥤ Type 1}

/-- On a relative Hodge class, pulling back along a map of pairs amounts to
applying the underlying map to the point at which it is evaluated. -/
theorem evaluateRelative_map {U : Subfunctor X} {V : Subfunctor Y}
    (u : Y ⟶ X) (h : V ≤ U.preimage u) (δ : HodgeH (relFreeAb U) 0) (p : Y.obj B) :
    evaluateRelative (HodgeH.map (relFreeAb.map u h) δ) p =
      evaluateRelative δ (u.app B p) := by
  rw [evaluateRelative, evaluateElement_map]
  apply congrArg (evaluateElement δ)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (relFreeAb.π_map u h) B)
    (FreeAbelianGroup.of p)).trans (congrArg ((relFreeAb.π U).app B) (freeAb.map_of u B p))

/- The Ext calculation and the evaluation of the original relative quotient
are kept separate, so checking the degree-zero class does not normalize both
constructions inside one scalar-evaluation expression. -/
private theorem symbolClass_zero_eq_mk₀ :
    symbolClass (k := k) (d := 0) =
      Ext.mk₀ (witnessed.fromRel
        (exists_jouanolouRel_of_unimodular (k := k) (d := 0)) ≫
        detCocycle (𝟙 (HodgeTest.sqZeroExt ⋙ affineSpace k 0))
          (volumeForm (k := k) (d := 0))) := by
  unfold symbolClass
  rw [witnessed.cocycleClass_apply, witnessed.universalClass_zero]
  change (Ext.mk₀ (witnessed.fromRel
    (exists_jouanolouRel_of_unimodular (k := k) (d := 0)))).comp
      (Ext.mk₀ (detCocycle (𝟙 (HodgeTest.sqZeroExt ⋙ affineSpace k 0))
        (volumeForm (k := k) (d := 0)))) rfl = _
  exact Ext.mk₀_comp_mk₀ _ _

private theorem symbolClass_zero_addEquiv :
    Ext.addEquiv₀ (symbolClass (k := k) (d := 0)) =
      witnessed.fromRel
        (exists_jouanolouRel_of_unimodular (k := k) (d := 0)) ≫
        detCocycle (𝟙 (HodgeTest.sqZeroExt ⋙ affineSpace k 0))
          (volumeForm (k := k) (d := 0)) := by
  rw [symbolClass_zero_eq_mk₀, ← Ext.addEquiv₀_symm_apply]
  exact (Ext.addEquiv₀).apply_symm_apply _

private theorem fromRel_apply_generator
    {C : Type 1} [Category C] {V L : C ⥤ Type 1}
    (R : Subfunctor (V ⊗ L)) {U : Subfunctor V}
    (hU : ∀ A : C, ∀ x ∈ U.obj A, ∃ l : L.obj A, (x, l) ∈ R.obj A)
    (c : C) (x : V.obj c) :
    (witnessed.fromRel hU).app c (relFreeAb.mk U x) =
      (abCoker.π (witnessed.boundary R 0)).app c
        (FreeAbelianGroup.of ((witnessed.noWitness R).inv.app c x)) := by
  have hπ : relFreeAb.π U ≫ witnessed.fromRel hU =
      freeAb.map (witnessed.noWitness R).inv ≫ abCoker.π (witnessed.boundary R 0) := rfl
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, freeAb.map_of] using
    ConcreteCategory.congr_hom (NatTrans.congr_app hπ c) (FreeAbelianGroup.of x)

private theorem symbolClass_zero_addEquiv_generator (c : HodgeTest k)
    (x : (HodgeTest.sqZeroExt ⋙ affineSpace k 0).obj c) :
    (Ext.addEquiv₀ (symbolClass (k := k) (d := 0))).app c
        (relFreeAb.mk (unimodular : Subfunctor (affineSpace k 0)) x) =
      (detCochain (volumeForm (k := k) (d := 0))).app c
        (FreeAbelianGroup.of ((witnessed.noWitness
          (jouanolouRel (𝟙 (HodgeTest.sqZeroExt ⋙ affineSpace k 0)))).inv.app c x)) := by
  rw [symbolClass_zero_addEquiv]
  change (detCocycle (𝟙 (HodgeTest.sqZeroExt ⋙ affineSpace k 0))
    (volumeForm (k := k) (d := 0))).app c
      ((witnessed.fromRel
        (exists_jouanolouRel_of_unimodular (k := k) (d := 0))).app c
          (relFreeAb.mk
            ((unimodular : Subfunctor (affineSpace k 0)).whisker HodgeTest.sqZeroExt) x)) = _
  rw [fromRel_apply_generator
    (jouanolouRel (𝟙 (HodgeTest.sqZeroExt ⋙ affineSpace k 0)))
    (exists_jouanolouRel_of_unimodular (k := k) (d := 0)) c x]
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply] using
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (pi_comp_detCocycle (𝟙 (HodgeTest.sqZeroExt ⋙ affineSpace k 0))
        (volumeForm (k := k) (d := 0))) c)
      (FreeAbelianGroup.of ((witnessed.noWitness
        (jouanolouRel (𝟙 (HodgeTest.sqZeroExt ⋙ affineSpace k 0)))).inv.app c x))

/-- The empty Grothendieck symbol has scalar one at every ordinary algebra point. -/
theorem evaluateRelative_symbolClass_zero (p : (affineSpace k 0).obj B) :
    evaluateRelative (symbolClass (k := k) (d := 0)) p = 1 := by
  let c := ordinaryTest B
  let x := (affineSpace k 0).map (ordinaryInclusion B) p
  have hpt : (relFreeAb unimodular).map (ordinaryInclusion B) (relFreeAb.mk unimodular p) =
      relFreeAb.mk unimodular x := by rfl
  change ordinaryScalar B ((Ext.addEquiv₀ (symbolClass (k := k) (d := 0))).app c
    ((relFreeAb unimodular).map (ordinaryInclusion B) (relFreeAb.mk unimodular p))) = 1
  rw [hpt, symbolClass_zero_addEquiv_generator]
  simp only [detCochain, volumeForm, freeAb.desc_of, ordinaryScalar]
  change (ExteriorAlgebra.algebraMapInv (R := B) (M := Fin 0 → B))
    (Matrix.det (_ : Matrix (Fin 0) (Fin 0) B) •
      (exteriorPower.ιMulti B 0 (M := Fin 0 → B)
        (_ : Fin 0 → (Fin 0 → B))).val) = 1
  rw [emptySymbol_coefficient, map_one]

/-- The chartwise multiplicity-one symbol in relative degree zero evaluates to one. -/
theorem evaluateRelative_eq_one_of_localSymbol {U : Subfunctor X}
    (δ : HodgeH (relFreeAb U) 0) (p : X.obj B)
    {P : (R : CommAlg k) → X.obj R → Prop} {g : Fin 0 → B}
    (h : IsLocalSymbol δ p P g 1) : evaluateRelative δ p = 1 := by
  obtain ⟨D, hU, h⟩ := h
  rw [one_smul] at h
  have he := congrArg (fun ξ ↦ evaluateRelative ξ (⟨𝟙 B⟩ : (reprBy B).obj B)) h
  rw [evaluateRelative_map, evaluateRelative_map, evaluateRelative_symbolClass_zero] at he
  have hp : (pointMap p).app B (⟨𝟙 B⟩ : (reprBy B).obj B) = p :=
    uliftCoyonedaEquiv.apply_symm_apply p
  exact (congrArg (evaluateRelative δ) hp).symm.trans he

/-- The degree-zero local-symbol condition of the upstream diagonal theorem
gives the value one on every diagonal field point. -/
theorem evaluateRelative_diagonal_eq_one [CharZero k]
    {δ : HodgeH (relFreeAb (offDiagonal X)) 0}
    (z : X.obj B) {a : EtaleChart 0 X} {O : Subfunctor (X ⊗ X)}
    (hz : (z, z) ∈ O.obj B) (hδ : IsDiagonalSymbolOn δ a O) :
    evaluateRelative δ (z, z) = 1 := by
  obtain ⟨φ, hφ⟩ := a.mem_locus_iff.mp (hδ.fst_mem_locus hz)
  exact evaluateRelative_eq_one_of_localSymbol δ (z, z) (hδ.isLocalSymbol hz hφ hφ)

end HodgeConjecture.HodgeAdapters
