module

public import HodgeConjecture.Correspondence.EndomorphismGraph
public import HodgeConjecture.Cycles.FunctionFieldResidue
public import HodgeConjecture.Cycles.ResidueDegree
public import HodgeConjecture.Cycles.RationalChowPushforward

/-!
# Two projection degrees of a retraction graph

Read the generic residue degree on a dominant support and zero on a
contracted support. The graph normalizations are unconditional.
Passage to Chow requires the indicated principal-divisor identities.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GraphProjectionDegree

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeCycles SchemeCorrespondence
open EndomorphismGraph

universe u

section Reading

variable {X Y : Scheme.{u}} (π : Y ⟶ X)

def value (W : IntegralClosedSubscheme Y) : ℚ := by
  classical
  letI : IsIntegral W.val.subscheme := W.property
  exact if IsDominant (W.val.subschemeι ≫ π) then
    (residueFieldDegree (W.val.subschemeι ≫ π) (genericPoint W.val.subscheme) : ℚ) else 0

def reading (δ : DimensionFunction Y) (n : ℤ) : cyclesOfDegree ℚ δ n →ₗ[ℚ] ℚ :=
  (Finsupp.linearCombination ℚ (value π)).comp (cyclesOfDegree ℚ δ n).subtype

theorem iso_value (W : IntegralClosedSubscheme Y) [IsIso (W.val.subschemeι ≫ π)] :
    value π W = 1 := by
  let : IsIntegral W.val.subscheme := W.property
  have he : residueFieldDegree (W.val.subschemeι ≫ π) (genericPoint W.val.subscheme) = 1 :=
    residueFieldMap_finrank_of_isIso _ _
  simp only [value, ite_eq_left (inferInstance : IsDominant (W.val.subschemeι ≫ π)), he,
    Nat.cast_one]

/-- The degree is unchanged when passing through the isomorphism
from a support to its image under a closed immersion. -/
theorem value_image {T : Scheme.{u}} (e : T ⟶ Y) [IsClosedImmersion e]
    (W : IntegralClosedSubscheme T) :
    value π (closedImageSubscheme e W) = value (e ≫ π) W := by
  let U := closedImageSubscheme e W
  let i : W.val.subscheme ≅ U.val.subscheme := closedImageSubschemeIso e W
  let : IsIntegral W.val.subscheme := W.property
  let : IsIntegral U.val.subscheme := U.property
  have he : i.hom ≫ U.val.subschemeι ≫ π = W.val.subschemeι ≫ e ≫ π :=
    closedImageSubschemeIso_hom_subschemeι_assoc e W π
  have hg := genericPoint_eq_of_isDominant i.hom
  have hd : IsDominant (W.val.subschemeι ≫ e ≫ π) ↔ IsDominant (U.val.subschemeι ≫ π) := by
    rw [← he]
    exact IsDominant.comp_iff i.hom _
  have hr : residueFieldDegree (W.val.subschemeι ≫ e ≫ π) (genericPoint W.val.subscheme) =
      residueFieldDegree (U.val.subschemeι ≫ π) (genericPoint U.val.subscheme) := by
    rw [← he, residueFieldDegree_comp_of_source_surjectiveOnStalks i.hom, hg]
  unfold value
  by_cases hm : IsDominant (W.val.subschemeι ≫ e ≫ π)
  · rw [ite_eq_left (hd.mp hm), ite_eq_left hm, hr]
  · rw [ite_eq_right (mt hd.mpr hm), ite_eq_right hm]

theorem degree_comp {T : Scheme.{u}} (e : T ⟶ Y) [IsClosedImmersion e] :
    (Finsupp.linearCombination ℚ (value π)).comp (closedImmersionPushforward ℚ e) =
      Finsupp.linearCombination ℚ (value (e ≫ π)) := by
  apply Finsupp.lhom_ext
  intro W a
  rw [LinearMap.comp_apply, closedImmersionPushforward_single, map_smul]
  change a • Finsupp.linearCombination ℚ (value π)
    (Finsupp.single (closedImageSubscheme e W) 1) = _
  rw [Finsupp.linearCombination_single, one_smul, value_image, Finsupp.linearCombination_single]

theorem reading_image (e : Y ⟶ Y) [IsClosedImmersion e] (δ : DimensionFunction Y)
    (hd : ∀ W, supportDegree δ (closedImageSubscheme e W) = supportDegree δ W)
    (n : ℤ) (z : cyclesOfDegree ℚ δ n) :
    reading π δ n (gradedClosedImmersionPushforwardWithCoefficients ℚ δ δ e hd n z) =
      reading (e ≫ π) δ n z :=
  LinearMap.congr_fun (degree_comp π e) z.val

variable [IsNoetherian Y] (δ : DimensionFunction Y) (n : ℤ)

def KillsPrincipal : Prop :=
  ∀ d, reading π δ n (cyclesOfDegreeRationalize δ n (principalRelation δ n d)) = 0

/-- The degree test is the divisor degree on the carrier, with each
component weighted by its own projection to the target. -/
theorem degree_principal (d : PrincipalRelationData δ n) :
    letI := d.1.val.property
    reading π δ n (cyclesOfDegreeRationalize δ n (principalRelation δ n d)) =
      Finsupp.linearCombination ℚ (value (d.1.val.val.subschemeι ≫ π))
        (Finsupp.mapRange (Int.castAddHom ℚ) (map_zero _)
          (principalDivisor d.1.val.val.subscheme d.2)) := by
  let := d.1.val.property
  change Finsupp.linearCombination ℚ (value π)
    (Finsupp.mapRange (Int.castAddHom ℚ) (map_zero _)
      (closedImmersionPushforward ℤ d.1.val.val.subschemeι
        (principalDivisor d.1.val.val.subscheme d.2))) = _
  rw [← closedImmersionPushforward_rationalize]
  exact LinearMap.congr_fun (degree_comp π d.1.val.val.subschemeι) _

theorem killsPrincipal_iff_dominant :
    KillsPrincipal π δ n ↔ ∀ d : PrincipalRelationData δ n,
      IsDominant (d.1.val.val.subschemeι ≫ π) →
      reading π δ n (cyclesOfDegreeRationalize δ n (principalRelation δ n d)) = 0 := by
  refine ⟨fun h d _ ↦ h d, ?_⟩
  intro h d
  by_cases hd : IsDominant (d.1.val.val.subschemeι ≫ π)
  · exact h d hd
  rw [degree_principal]
  have hz : value (d.1.val.val.subschemeι ≫ π) = 0 := by
    funext W
    have hn : ¬IsDominant (W.val.subschemeι ≫ d.1.val.val.subschemeι ≫ π) :=
      fun _ ↦ hd (IsDominant.of_comp W.val.subschemeι _)
    exact ite_eq_right hn
  rw [hz, Finsupp.linearCombination_zero_apply]

theorem descends_iff :
    (∃ D : RationalChowGroup δ n →ₗ[ℚ] ℚ,
      ∀ z, D (rationalClassMap δ n z) = reading π δ n z) ↔ KillsPrincipal π δ n := by
  constructor
  · rintro ⟨D,hD⟩ d
    rw [← hD, rationalClassMap_principalRelation, map_zero]
  · intro h
    have hk : rationalPrincipalRelations δ n ≤ LinearMap.ker (reading π δ n) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨d,rfl⟩
      exact h d
    exact ⟨(rationalPrincipalRelations δ n).liftQ (reading π δ n) hk, fun _ ↦ rfl⟩

theorem killsPrincipal_comp (e : Y ⟶ Y) [IsClosedImmersion e]
    (hd : ∀ W, supportDegree δ (closedImageSubscheme e W) = supportDegree δ W)
    (h : KillsPrincipal π δ n) : KillsPrincipal (e ≫ π) δ n := by
  intro d
  rw [← reading_image π e δ hd, gradedClosedImmersionPushforward_rationalize,
    gradedClosedImmersionPushforward_principalRelation]
  exact h _

end Reading

variable {X S : Scheme.{u}} (p : X ⟶ S) [IsSeparated p] [IsIntegral X]
  (g : X ⟶ X) (hg : g ≫ p = p)

theorem graph_leg (π : pullback p p ⟶ X) :
    (sourceIso p g hg).hom ≫ (support p g hg).val.subschemeι ≫ π =
      embedding p g hg ≫ π := by
  rw [← Category.assoc]
  exact congrArg (fun a ↦ a ≫ π) (embedding p g hg).toImage_imageι

theorem graph_fst : value (pullback.fst p p) (support p g hg) = 1 := by
  have he := graph_leg p g hg (pullback.fst p p)
  rw [fst] at he
  let : IsIso ((sourceIso p g hg).hom ≫ (support p g hg).val.subschemeι ≫ pullback.fst p p) :=
    he.symm ▸ inferInstanceAs (IsIso (𝟙 X))
  let : IsIso ((support p g hg).val.subschemeι ≫ pullback.fst p p) :=
    IsIso.of_isIso_comp_left (sourceIso p g hg).hom _
  exact iso_value _ _

theorem graph_snd_iso [IsIso g] : value (pullback.snd p p) (support p g hg) = 1 := by
  have he := graph_leg p g hg (pullback.snd p p)
  rw [snd] at he
  let : IsIso ((sourceIso p g hg).hom ≫ (support p g hg).val.subschemeι ≫ pullback.snd p p) := by
    rw [he]
    infer_instance
  let : IsIso ((support p g hg).val.subschemeι ≫ pullback.snd p p) :=
    IsIso.of_isIso_comp_left (sourceIso p g hg).hom _
  exact iso_value _ _

theorem graph_snd_retraction (hid : g ≫ g = g) (hne : g ≠ 𝟙 X) :
    value (pullback.snd p p) (support p g hg) = 0 := by
  have hn : ¬ IsDominant ((support p g hg).val.subschemeι ≫ pullback.snd p p) := by
    intro h
    have he := graph_leg p g hg (pullback.snd p p)
    rw [snd] at he
    have hdom : IsDominant g := by
      rw [← he]
      infer_instance
    exact hne (ext_of_isDominant_of_isSeparated p (hg.trans (Category.id_comp p).symm)
      g (hid.trans (Category.comp_id g).symm))
  exact ite_eq_right hn

variable (k : Type u) [Field k] (b : S ⟶ Spec (.of k))
  [LocallyOfFiniteType (p ≫ b)] [LocallyOfFiniteType (graphPairStructure k p b)]

local notation "δ" => graphPairDimensionFunction k p b
local notation "n" => graphChowDimension k p b

theorem reading_cycle (π : pullback p p ⟶ X) :
    reading π δ n (cycle p g hg k b) = value π (support p g hg) := by
  change Finsupp.linearCombination ℚ (value π) (Finsupp.single (support p g hg) 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

variable [IsNoetherian (pullback p p)]

/-- Separation only needs vanishing of the two scalar projection degrees
on principal generators. No intersection product on the pair is needed. -/
theorem independent_of_degrees (hid : g ≫ g = g) (hne : g ≠ 𝟙 X)
    (h₁ : KillsPrincipal (pullback.fst p p) δ n)
    (h₂ : KillsPrincipal (pullback.snd p p) δ n) :
    Function.Injective (pair (graphChowClass k p b 1) (chow p g hg k b)) := by
  obtain ⟨D,hd⟩ := (descends_iff _ _ _).mpr h₁
  obtain ⟨E,he⟩ := (descends_iff _ _ _).mpr h₂
  change Function.Injective (pair (chow p (𝟙 X) (Category.id_comp p) k b) _)
  rw [injective_iff_map_eq_zero]
  rintro ⟨s,t⟩ hs
  have hD := congrArg D hs
  have hE := congrArg E hs
  simp only [pair_apply, chow, map_add, map_smul, hd, he, reading_cycle, graph_fst,
    graph_snd_iso p (𝟙 X), graph_snd_retraction p g hg hid hne, smul_eq_mul,
    mul_one, mul_zero, add_zero, map_zero] at hD hE
  rw [hE, zero_add] at hD
  exact Prod.ext hE hD

omit [IsSeparated p] in
/-- Factor exchange reduces the needed projection formula to one leg. -/
theorem killsPrincipal_snd (h : KillsPrincipal (pullback.fst p p) δ n) :
    KillsPrincipal (pullback.snd p p) δ n := by
  let e := (pullbackSymmetry p p).hom
  have hf : e ≫ pullback.fst p p = pullback.snd p p := pullbackSymmetry_hom_comp_fst _ _
  have hs : e ≫ graphPairStructure k p b = graphPairStructure k p b := by
    rw [graphPairStructure, ← Category.assoc, hf, ← Category.assoc, ← pullback.condition,
      Category.assoc]
  have hd (W : IntegralClosedSubscheme (pullback p p)) :
      supportDegree δ (closedImageSubscheme e W) = supportDegree δ W := by
    rw [supportDegree_closedImageSubscheme, supportDegree]
    simpa only [hs, graphPairDimensionFunction] using
      (DimensionFunction.ofLocallyOfFiniteType_apply_of_isOpenImmersion k
        (graphPairStructure k p b) e (ambientGenericPoint W)).symm
  rw [← hf]
  exact killsPrincipal_comp _ _ _ e hd h

theorem independent_of_fst (hid : g ≫ g = g) (hne : g ≠ 𝟙 X)
    (h : KillsPrincipal (pullback.fst p p) δ n) :
    Function.Injective (pair (graphChowClass k p b 1) (chow p g hg k b)) :=
  independent_of_degrees p g hg k b hid hne h (killsPrincipal_snd p k b h)

end HodgeConjecture.GraphProjectionDegree
