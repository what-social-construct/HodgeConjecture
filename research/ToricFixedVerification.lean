module

public import HodgeConjecture.Realization.QuadricGraphDescent
public import HodgeConjecture.Realization.Betti.QuadricSampleCycles
public import HodgeConjecture.Realization.Chow.ToricFixedExchange
public import HodgeConjecture.Realization.Betti.QuadricRestricted
public import Lean.Util.CollectAxioms
import Mathlib.Tactic.NormNum

/-!
# Fixed vertices and signed Chow correspondences

The quadric examples test specialization and the recovery of raw ruling
cycles. No identification of the specialization kernel with a Hodge
subspace is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory HodgeConjecture
open SplitChowCorrespondence SplitResidualProbes

section

open ToricResidualExclusion DiagonalToric ProjectiveToric DiagonalWeights

example {Y : Scheme.{0}} (f : Y ⟶ variety ℚ (Fin 3)) (h : ∀ y, supported ℚ (f y) 0 1)
    (ha : f ≫ flipAction 0 = f) (hb : f ≫ flipAction 1 = f) :
    f = (f ≫ structureMap weight ℚ) ≫ vertex ℚ (by decide : (0 : Fin 3) ≠ 1) :=
  (fixed_on_chart_iff_vertex (by decide : (0 : Fin 3) ≠ 1) f h).mp ⟨ha, hb⟩

example (x : EndAlgebra ℚ (Fin 1)) :
    action ℚ (signedCorrespondence ℚ (residual ℚ (Fin 1))) x = 0 := by
  rw [action_signedCorrespondence, residual_eq_bot]
  have h := LinearMap.mem_range_self (signedProjection ℚ (⊥ : Submodule ℚ
    (EndAlgebra ℚ (Fin 1)))) x
  rw [range_signedProjection] at h
  exact (show Submodule.span ℚ (generators ℚ (Fin 1) ∩
      ((⊥ : Submodule ℚ (EndAlgebra ℚ (Fin 1))) : Set _)) ≤ ⊥ from
    Submodule.span_le.mpr fun _ hx ↦ hx.2) h

-- A single orientation is preserved by signs and lost under reversal.
example : LinearMap.range (signedProjection ℚ (Submodule.span ℚ {edge ℚ false true})) ≠
    Submodule.span ℚ {edge ℚ false true} := by
  have hu : Submodule.span ℚ {edge ℚ false true} ≤ residual ℚ Bool :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr
      (SplitDiagonalAction.edge_mem_residual ℚ (by decide))
  intro he
  have hs := (range_signedProjection_iff ℚ _ hu).mp he
  have hr := hs.2 _ (Submodule.subset_span (Set.mem_singleton (edge ℚ false true)))
  rw [SplitChowTranspose.reverse_edge] at hr
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hr
  have h := congrArg (fun x ↦ matrixAlgEquiv ℚ Bool x false true) ha
  simp only [map_smul, Matrix.smul_apply, edge_entries] at h
  simp at h

-- A constant vertex satisfies the two basic support laws for any comparison.
example {Z H : Type*} [AddCommGroup Z] [Module ℚ Z] [AddCommGroup H] [Module ℚ H]
    (cl : Z →ₗ[ℚ] H) (L : EndAlgebra ℚ Bool →ₗ[ℚ] H) :
    Nonempty (Support ℚ cl L (Spec (.of ℚ))) := by
  refine ⟨⟨fun _ _ ↦ vertex ℚ (by decide : false ≠ true), fun _ _ ↦ rfl, ?_⟩⟩
  intro t x hx ha hb
  exact vertex_act ℚ (by decide : false ≠ true) (flipCharacter t)

end

section

open QuadricRulingRepresentatives (betti)
open QuadricSpecialization (specialize)
open QuadricRulingTransport (cubic_specialization quadratic_specialization)
open QuadricSheetExchange (cubic_eq_neg_alt range_residual_eq)
open QuadricResidualTransport (alternating_source)

local notation "U" => residual ℂ Bool ⊓ Submodule.comap betti (LinearMap.ker specialize)

private theorem cubic_mem : cubic ℂ false true ∈ U := by
  refine ⟨?_, cubic_specialization.2⟩
  rw [residual_eq_span]
  exact Submodule.subset_span ⟨false, true, by decide, Or.inr rfl⟩

example : LinearMap.range (signedProjection ℂ U) = U := by
  rw [range_signedProjection]
  refine le_antisymm (Submodule.span_le.mpr fun _ hx ↦ hx.2) ?_
  have hc : cubic ℂ false true ∈ Submodule.span ℚ (generators ℂ Bool ∩ (U : Set _)) :=
    Submodule.subset_span ⟨⟨false, true, by decide, Or.inr rfl⟩, cubic_mem⟩
  rw [cubic_eq_neg_alt, Submodule.neg_mem_iff] at hc
  conv_lhs => rw [← range_residual_eq, alternating_source]
  exact (Submodule.span_singleton_le_iff_mem _ _).mpr hc

example :
    action ℂ (signedCorrespondence ℂ U) (edge ℂ false true) =
      (-1 / 2 : ℚ) • cubic ℂ false true := by
  have hq : quadratic ℂ false true ∉ U := fun h ↦ quadratic_specialization h.2
  rw [action_signedCorrespondence, signedProjection_edge ℂ U (by decide : false ≠ true),
    selectedProbe, ite_eq_right hq, selectedProbe, ite_eq_left cubic_mem, zero_add]

end

section

open ToricVertexClasses SchemeCycles

attribute [local instance] ToricSupportedComparison.toric_noetherian

-- The coordinate t² still gives a finite curve in the two-label case.
example : IsFinite (DiagonalVertexCurve.curve (by decide : false ≠ true)) :=
  DiagonalVertexCurve.curve_finite _

-- No common endpoint and no smoothness assumption.
example :
    vertexClass (by decide : (0 : Fin 4) ≠ 1) = vertexClass (by decide : (2 : Fin 4) ≠ 3) :=
  vertexClass_eq _ _

-- Even a subspace that is not stable under reversal defines a symmetric selector.
example :
    pairExchange ℚ (signedCorrespondence ℚ (Submodule.span ℚ {edge ℚ false true})) =
      signedCorrespondence ℚ (Submodule.span ℚ {edge ℚ false true}) :=
  pairExchange_signedCorrespondence _ _

-- The vertex map cannot recover the nonzero alternating Betti class
-- on the smooth quadric before quotienting by algebraic classes.
example : ¬ ∃ P : RationalChowGroup (ToricVertexClasses.grading Bool) 0 →ₗ[ℚ]
    ProjectiveLineProductBetti.ProductH2,
    P (ToricVertexClasses.realize ℂ (cubic ℂ false true)) =
      QuadricRulingRepresentatives.betti (cubic ℂ false true) := by
  rintro ⟨P, hp⟩
  rw [realize_cubic (by decide : false ≠ true) ℂ, map_zero] at hp
  exact QuadricRestricted.cancellation.2.2.1 hp.symm

end

section

open ExchangeReadings

-- No alternating lines survive on one label, for any selector.
example (U : Submodule ℚ (EndAlgebra ℚ (Fin 1))) : alternatingCorrespondence ℚ U = 0 := by
  apply (pairActionEquiv ℚ (Fin 1)).injective
  rw [alternatingCorrespondence, AlgEquiv.apply_symm_apply, map_zero]
  exact (comp_alternatingProjection_eq_zero_iff ℚ U LinearMap.id).mpr
    (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)

-- Neither ordered value lifts, yet their difference has the required lift.
example (s t : ℚ) (hne : s + t ≠ 0) :
    let cl := (LinearMap.id : Module.End ℚ ℚ).prod (-LinearMap.id)
    let ℓ := LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ
    (s,t) ∉ LinearMap.range cl ∧ (t,s) ∉ LinearMap.range cl ∧
      cl (onePair cl ℓ 1 (-1) ((t,s) - (s,t))) = (t,s) - (s,t) := by
  intro cl ℓ
  let T := (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap
  have out (a b : ℚ) (h : a + b ≠ 0) : (a,b) ∉ LinearMap.range cl := by
    rintro ⟨r,hr⟩
    exact h ((congrArg (fun p : ℚ × ℚ ↦ p.1 + p.2) hr.symm).trans (add_neg_cancel r))
  have hd : ∀ p ∈ (⊤ : Submodule ℚ (ℚ × ℚ)), ℓ p = 0 → T p = p := by
    rintro ⟨a,b⟩ _ he
    change a - b = 0 at he
    rw [sub_eq_zero.mp he]
    rfl
  have hb : cl (-1) = T (cl 1) := by
    change ((-1, - -1) : ℚ × ℚ) = (-1, 1)
    rw [neg_neg]
  have hn : ℓ (cl 1) ≠ 0 := by
    change (1 : ℚ) - -1 ≠ 0
    norm_num
  refine ⟨out _ _ hne, out _ _ (by rwa [add_comm]), ?_⟩
  rw [realize_onePair cl T ⊤ ℓ hd (by trivial) hb hn (by trivial)]
  apply sign_of_negative
  rw [map_sub, neg_sub]
  rfl

-- Without detection, a nonzero matching reading can give a false positive.
example :
    let cl := LinearMap.inl ℚ ℚ ℚ
    let T := (-1 : Module.End ℚ (ℚ × ℚ))
    let w := LinearMap.fst ℚ ℚ ℚ
    let x := ((1,1) : ℚ × ℚ)
    T x = -x ∧ w x ∈ readings cl T ⊤ w ∧ x ∉ LinearMap.range cl := by
  intro cl T w x
  refine ⟨rfl, (mem_readings _ _ _ _ _).mpr ⟨1,-1,by trivial,map_neg cl 1,rfl⟩, ?_⟩
  rintro ⟨a,h⟩
  exact zero_ne_one (congrArg Prod.snd h : (0 : ℚ) = 1)

end

section

open QuadricAlternatingLift QuadricRulingPush ProjectiveLineProductBetti
open QuadricRulingRepresentatives (betti)
open ProjectiveLineProductChowFiberRealization SchemeCycles

-- Nonzero defect on the vertical ruling. Adding half the ruling sum
-- recovers the full class from the conjugation-graph calculation.
example :
    realize (representative firstClass + (1 / 2 : ℚ) • (vertical + cyclePush vertical)) =
      firstClass := by
  apply ExchangeReadings.add_half_defect realize ProjectiveLineProductGraph.swap (realize_representative firstClass)
  rw [map_add, vertical_exchange]
  have h : realize vertical = firstClass := by
    rw [realize, LinearMap.comp_apply, vertical, class_cycleSection, fiberChowSection_first,
      ordinaryChowCycleClass_first]
  rw [h]

example (U : Submodule ℚ QuadricCollision.Pairs) (x : QuadricCollision.Pairs) :
    representative (betti (action ℂ (alternatingCorrespondence ℂ U) x)) =
      QuadricRulingTransport.cycle (action ℂ (alternatingCorrespondence ℂ U) x) :=
  representative_alternating U x

end

section

open SplitChowTranspose

-- A single ordered edge meets both signs for two labels.
private theorem edge_fullSample :
    FullSample ℚ (residual ℚ Bool) (edge ℚ false true) := by
  intro i j hij
  cases i <;> cases j <;> first | exact (hij rfl).elim |
    constructor <;> intro _ <;>
      norm_num [pairReading_apply, symmetricReading_apply, edge_entries, -matrixAlgEquiv_apply]

example (U : Submodule ℚ (EndAlgebra ℚ Bool)) (hu : U ≤ residual ℚ Bool) :
    FullSample ℚ U (signedProjection ℚ U (edge ℚ false true)) :=
  fullSample_signedProjection ℚ U hu edge_fullSample

-- This sample belongs to the proposed image, but its reverse does not.
-- Dropping stability of the algebraic preimage loses the implication.
example :
    let V := Submodule.span ℚ {edge ℚ false true}
    ∃ x ∈ residual ℚ Bool, x ∈ V ∧ FullSample ℚ (residual ℚ Bool) x ∧
      ¬ residual ℚ Bool ≤ V := by
  intro V
  refine ⟨_, SplitDiagonalAction.edge_mem_residual ℚ (by decide : false ≠ true),
    Submodule.subset_span (Set.mem_singleton _), edge_fullSample, ?_⟩
  intro h
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
    (h (SplitDiagonalAction.edge_mem_residual ℚ (by decide : true ≠ false)))
  have he := congrArg (fun x ↦ matrixAlgEquiv ℚ Bool x false true) ha
  simp only [map_smul, Matrix.smul_apply, edge_entries] at he
  simp at he

-- Retaining only one orientation does not respect the reversal of the
-- kernel. Even the coefficient of a surviving cubic then fails to descend.
example :
    let L := (Matrix.entryLinearMap ℚ ℚ true false).comp
      (matrixAlgEquiv ℚ Bool).toLinearEquiv.toLinearMap
    L (cubic ℚ false true) ≠ 0 ∧ ¬ Stable ℚ (residual ℚ Bool ⊓ LinearMap.ker L) ∧
      ¬ ∃ w : ℚ →ₗ[ℚ] ℚ, ∀ x ∈ residual ℚ Bool, w (L x) = pairReading ℚ false true x := by
  intro L
  have h₀ : L (edge ℚ true false) = 0 := by
    change matrixAlgEquiv ℚ Bool (edge ℚ true false) true false = 0
    simp only [edge_entries]
    decide
  have h₁ : L (edge ℚ false true) = 1 := by
    change matrixAlgEquiv ℚ Bool (edge ℚ false true) true false = 1
    simp only [edge_entries, and_self, ite_true]
  have hr := SplitDiagonalAction.edge_mem_residual ℚ (by decide : true ≠ false)
  refine ⟨?_, ?_, ?_⟩
  · rw [cubic_eq ℚ (by decide : false ≠ true), map_sub, h₀, h₁]
    norm_num
  · intro hs
    have hz : L (reverseMap ℚ (edge ℚ true false)) = 0 := (hs.2 _ ⟨hr,h₀⟩).2
    rw [reverse_edge, h₁] at hz
    exact one_ne_zero hz
  · rintro ⟨w,hw⟩
    have he := hw _ hr
    rw [h₀, map_zero, pairReading_apply, edge_entries, edge_entries] at he
    norm_num at he

-- The generic sample theorem also applies without any unequal pairs.
example (U : Submodule ℚ (EndAlgebra ℚ Empty)) : FullSample ℚ U 0 :=
  fun i ↦ nomatch i

-- Both readings can be made on the actual Betti image of the quadric.
example (x : QuadricCollision.Pairs) :
    ProjectiveLineProductGraph.swap (QuadricRulingRepresentatives.betti x) =
      QuadricRulingRepresentatives.betti x ∧
      QuadricSpecialization.specialize (QuadricRulingRepresentatives.betti x) = 0 ↔
    QuadricRulingRepresentatives.betti x = 0 := by
  rw [QuadricPairReadings.fixed_iff, QuadricPairReadings.specialize_iff,
    ← map_zero QuadricRulingRepresentatives.betti, QuadricPairReadings.betti_eq_iff,
    map_zero, map_zero, and_comm]

-- On the whole Betti group the toric sign projection is the geometric one.
example :
    InvolutionSplitting.sign
        (ToricDetection.exchange ℂ QuadricRulingRepresentatives.Plane
          QuadricRulingRepresentatives.betti) =
      InvolutionSplitting.sign ProjectiveLineProductGraph.swap :=
  congrArg InvolutionSplitting.sign QuadricPairReadings.exchange_eq

end

section

open ToricTransport SplitChowTranspose

-- One orientation survives. The algebraic preimage is everything in R,
-- yet no linear operation on representatives can reverse 0 into 1.
example :
    let L := (Matrix.entryLinearMap ℚ ℚ true false).comp
      (matrixAlgEquiv ℚ Bool).toLinearEquiv.toLinearMap
    let c : Module.End ℚ ℚ := LinearMap.id
    Stable ℚ (residual ℚ Bool ⊓ Submodule.comap L (LinearMap.range c)) ∧
      (move ℚ L c (reverseMap ℚ) (edge ℚ true false,0)).2 = 1 ∧
      ¬ ∃ F T, Compatible ℚ (residual ℚ Bool) c L F T := by
  intro L c
  have h₀ : L (edge ℚ true false) = 0 := by
    change matrixAlgEquiv ℚ Bool (edge ℚ true false) true false = 0
    simp only [edge_entries]
    decide
  have h₁ : L (edge ℚ false true) = 1 := by
    change matrixAlgEquiv ℚ Bool (edge ℚ false true) true false = 1
    simp only [edge_entries, and_self, ite_true]
  refine ⟨?_,?_,?_⟩
  · have hs : Stable ℚ (residual ℚ Bool) :=
      ⟨fun _ _ hx ↦ (SplitDiagonalAction.residual_stable ℚ _ _).mpr hx,
        fun _ hx ↦ reverse_mem_residual ℚ hx⟩
    apply stable_of_probes_mod ℚ _ L (fun _ ↦ 1) (1 : CycleOperators.actions c c) le_rfl hs
    exact fun _ _ _ ↦ ⟨fun _ ↦ ⟨_,rfl⟩, ⟨_,rfl⟩⟩
  · simp only [move_apply, reverse_edge, h₀, h₁, sub_zero, zero_add, c, LinearMap.id_apply]
  · rintro ⟨F,T,h⟩
    have he := (h _ (SplitDiagonalAction.edge_mem_residual ℚ
      (by decide : true ≠ false)) 0 h₀.symm).2
    rw [map_zero, map_zero, reverse_edge, h₁] at he
    exact zero_ne_one he

-- With no labels even zero operators satisfy all the comparison tests.
example {Z C H : Type} [AddCommGroup Z] [Module ℚ Z] [AddCommGroup C] [Module ℚ C]
    [AddCommGroup H] [Module ℚ H] (q : Z →ₗ[ℚ] C) (cl : C →ₗ[ℚ] H)
    (L : EndAlgebra ℚ Empty →ₗ[ℚ] H) :
    OnProbes ℚ ⊥ L (fun _ ↦ 0) (0 : CycleOperators.actions q cl) := by
  rintro _ ⟨i,_⟩
  exact nomatch i

end

section

open SchemeCycles CycleOperators ToricTransport QuadricAlgebraicActions
open ProjectiveLineProductGraph ProjectiveLineProductChow ProjectiveLineProductChowFiberRealization
open QuadricRulingPush QuadricRulingRepresentatives

local notation "q" => rationalClassMap (dimensionFunction ℂ) 1
local notation "f" => projectiveLineProductStructureMorphism ℂ
local notation "hd" => InvolutionCycleClass.degree f swapScheme swapScheme_over

-- Actual scheme pushforward is the reversal in the simultaneous action.
private def rulingExchange : actions q ordinaryChowCycleClass :=
  ofInvolution f swapScheme swapScheme_over (dimensionFunction ℂ) hd 1 2
    ordinaryChowCycleClass ((InvolutionCycleClass.commutes_iff f swapScheme swapScheme_over
      (dimensionFunction ℂ) hd 1 2 ordinaryChowCycleClass).mp realize_push)

example : rulingExchange.val.1 = cyclePush ∧ rulingExchange.val.2.1 = push ∧
    rulingExchange.val.2.2 = swap ∧ rulingExchange ^ 2 = 1 :=
  ⟨rfl,rfl,rfl,
    ofInvolution_sq f swapScheme swapScheme_over (dimensionFunction ℂ) hd 1 2 _ _ swapScheme_comp⟩

private def rulingFlip : actions q ordinaryChowCycleClass :=
  ⟨(-1, -1, -1), fun z ↦ map_neg q z, fun a ↦ map_neg ordinaryChowCycleClass a⟩

example : OnProbes ℂ (residual ℂ Bool) betti (fun _ ↦ rulingFlip) rulingExchange :=
  fun _ _ hx ↦ ⟨fun t ↦ (betti_flip t hx).symm, (betti_reverseMap hx).symm⟩

example : Function.Surjective ordinaryChowCycleClass :=
  QuadricSampleCycles.covers_of_vertical ordinaryChowCycleClass
    QuadricSampleCycles.vertical_realizes realize_push

end

section

open QuadricIncidenceComparison QuadricGraphOperators QuadricExchangeGraph
open ProjectiveLineProductBetti SplitChowTranspose ToricTransport
open CategoryTheory.Limits SchemeCorrespondence GraphProjectionDegree SchemeCycles

-- The actual projected comparison separates two symmetric probes, including
-- on the first label's reflection, and covers the entire cohomology group.
example :
    let L := comparison (0 : Fin 3) 1 2
    let U := residual ℂ (Fin 3)
    L (quadratic ℂ 0 1) = firstClass ∧ L (quadratic ℂ 1 2) = secondClass ∧
      U.map L = ⊤ ∧ OnProbes ℂ U L (operators 0 1 2) 1 := by
  have h := images (by decide : (0 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 2)
    (by decide : (2 : Fin 3) ≠ 0)
  exact ⟨h.1, h.2, covers (by decide) (by decide) (by decide), onProbes (by decide) (by decide) _⟩

example : ¬ ∃ a b : ℚ, ∀ x ∈ residual ℂ (Fin 3),
    comparison 0 1 2 (flipMap ℂ 0 x) =
      a • comparison 0 1 2 x + b • comparison 0 1 2 (reverseMap ℂ x) :=
  beyond_reversal (by decide) (by decide) (by decide)

example : (evaluate (weightedCycle (-1) 1)).val.2.2 firstClass = -firstClass ∧
    (evaluate (weightedCycle (-1) 1)).val.2.2 secondClass = secondClass := by
  rw [evaluate_weighted, weights_flip]
  exact ⟨QuadricRetraction.flip_first, QuadricRetraction.flip_second⟩

example (x : EndAlgebra ℂ (Fin 3)) :
    (byDegrees (weightedCycle (-1) 1)).val.2.2 (comparison 0 1 2 x) =
      comparison 0 1 2 (SplitChowCorrespondence.action ℂ (flipCorrespondence ℂ 0) x) := by
  rw [degrees_agree, evaluate_weighted, weights_flip, action_flipCorrespondence,
    ← intertwines (by decide : (0 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 2),
    at_first (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 0)]

local notation "δ" => graphPairDimensionFunction ℂ f (𝟙 _)
local notation "n" => graphChowDimension ℂ f (𝟙 _)

-- No principal-degree hypothesis is needed on the quadric.
open QuadricGraphDescent

example : KillsPrincipal (pullback.fst f f) δ n ∧ KillsPrincipal (pullback.snd f f) δ n :=
  ⟨QuadricGenericFiber.killsPrincipal_fst ℂ, QuadricGenericFiber.killsPrincipal_snd ℂ⟩

example : Function.Injective (EndomorphismGraph.pair diagonalClass retractionClass) :=
  QuadricGraphDescent.separated

example (a b : ℚ) : degrees (graphSection (a,b)) = (a,b) := degrees_section _

example : byClass (diagonalClass - (2 : ℚ) • retractionClass) = QuadricRetraction.flip :=
  byClass_reflection

example (x : EndAlgebra ℂ (Fin 3)) (t : Fin 3) :
    (byClass (graphSection (weight 0 1 t, weight 1 2 t))).val.2.2 (comparison 0 1 2 x) =
      comparison 0 1 2 (SplitChowCorrespondence.action ℂ (flipCorrespondence ℂ t) x) :=
  class_flip (by decide) (by decide) t x

example : exchangeClass - diagonalClass ∈ LinearMap.ker degrees :=
  exchange_difference_mem_ker

example : byClass exchangeClass = 1 := byClass_exchange

-- Residue weights work over an arbitrary field, in particular the
-- residue field at a generic point.
example (K : Type) [Field K] (u : (projectiveLine K).functionFieldˣ) :
    GenericFiberDegree.degree (projectiveLine K ↘ Spec (.of K))
      (principalDivisor (projectiveLine K) u) = 0 :=
  GenericFiberDegree.projectiveLine_principal_degree K u

end

open Lean Elab Command in
run_cmd do
  let env ← Lean.getEnv
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  let declarations := [
      `HodgeConjecture.ToricResidualExclusion.fixed_on_chart_iff_vertex,
      `HodgeConjecture.ToricResidualExclusion.fixed_iff_unique_vertex,
      `HodgeConjecture.ToricResidualExclusion.FixedFamily,
      `HodgeConjecture.ToricResidualExclusion.exists_unique_fixed_family,
      `HodgeConjecture.ToricResidualExclusion.exists_unique_vertex_labels,
      `HodgeConjecture.ToricResidualExclusion.fixedFamilyEquiv,
      `HodgeConjecture.ToricResidualExclusion.fixedFamilyEquiv_supported,
      `HodgeConjecture.ToricResidualExclusion.fixed_iff_all_characters,
      `HodgeConjecture.ToricResidualExclusion.fixedFamilyEquiv_comp,
      `HodgeConjecture.SplitResidualProbes.stable_eq_span,
      `HodgeConjecture.SplitResidualProbes.vanishes_on_stable_iff,
      `HodgeConjecture.SplitResidualProbes.selectedProbe,
      `HodgeConjecture.SplitResidualProbes.signedProjection,
      `HodgeConjecture.SplitResidualProbes.signedProjection_diagonal,
      `HodgeConjecture.SplitResidualProbes.signedProjection_edge,
      `HodgeConjecture.SplitResidualProbes.signedProjection_quadratic,
      `HodgeConjecture.SplitResidualProbes.signedProjection_cubic,
      `HodgeConjecture.SplitResidualProbes.range_signedProjection,
      `HodgeConjecture.SplitResidualProbes.signedProjection_idempotent,
      `HodgeConjecture.SplitResidualProbes.pairActionEquiv,
      `HodgeConjecture.SplitResidualProbes.pairActionEquiv_apply,
      `HodgeConjecture.SplitResidualProbes.signedCorrespondence,
      `HodgeConjecture.SplitResidualProbes.signedCorrespondence_idempotent,
      `HodgeConjecture.SplitResidualProbes.action_signedCorrespondence,
      `HodgeConjecture.SplitResidualProbes.Stable,
      `HodgeConjecture.SplitResidualProbes.generator_flip,
      `HodgeConjecture.SplitResidualProbes.generator_reverse,
      `HodgeConjecture.SplitResidualProbes.range_signedProjection_iff,
      `HodgeConjecture.SplitResidualProbes.exists_action_iff,
      `HodgeConjecture.RestrictedVariations.exists_compatible_section,
      `HodgeConjecture.ToricResidualExclusion.generator_fixed,
      `HodgeConjecture.ToricResidualExclusion.generator_vertex,
      `HodgeConjecture.ToricResidualExclusion.generator_separated,
      `HodgeConjecture.GeometricHodge.signed_projector_image,
      `HodgeConjecture.GeometricHodge.signed_correction_square,
      `HodgeConjecture.GeometricHodge.at_iff_signed_correspondence,
      `HodgeConjecture.GeometricHodge.at_iff_signed_probes,
      `HodgeConjecture.GeometricHodge.counterexample_forces_signed_vertex,
      `HodgeConjecture.GeometricHodge.at_of_signed_intersections,
      `HodgeConjecture.DiagonalTestCurve.comp_chart,
      `HodgeConjecture.DiagonalTestCurve.overlap_of_rescale,
      `HodgeConjecture.DiagonalTestCurve.glueOpposites,
      `HodgeConjecture.ProjectiveLineProper.projectiveLine_isProper,
      `HodgeConjecture.DiagonalToric.vertexEval_gradedTranspose,
      `HodgeConjecture.DiagonalToric.vertex_transpose,
      `HodgeConjecture.DiagonalVertexCurve.height,
      `HodgeConjecture.DiagonalVertexCurve.height_transpose,
      `HodgeConjecture.DiagonalVertexCurve.powers,
      `HodgeConjecture.DiagonalVertexCurve.evaluate,
      `HodgeConjecture.DiagonalVertexCurve.evaluate_single,
      `HodgeConjecture.DiagonalVertexCurve.evaluate_forward,
      `HodgeConjecture.DiagonalVertexCurve.evaluate_reverse,
      `HodgeConjecture.DiagonalVertexCurve.evaluate_diagonal,
      `HodgeConjecture.DiagonalVertexCurve.evaluate_zero,
      `HodgeConjecture.DiagonalVertexCurve.chartMap,
      `HodgeConjecture.DiagonalVertexCurve.chartMap_over,
      `HodgeConjecture.DiagonalVertexCurve.overlap,
      `HodgeConjecture.DiagonalVertexCurve.curve,
      `HodgeConjecture.DiagonalVertexCurve.x_curve,
      `HodgeConjecture.DiagonalVertexCurve.y_curve,
      `HodgeConjecture.DiagonalVertexCurve.curve_over,
      `HodgeConjecture.DiagonalVertexCurve.zero_section,
      `HodgeConjecture.DiagonalVertexCurve.infinity_section,
      `HodgeConjecture.DiagonalVertexCurve.zero,
      `HodgeConjecture.DiagonalVertexCurve.infinity,
      `HodgeConjecture.DiagonalVertexCurve.unitParameter,
      `HodgeConjecture.DiagonalVertexCurve.unit_ne_generic,
      `HodgeConjecture.DiagonalVertexCurve.unit_eq,
      `HodgeConjecture.DiagonalVertexCurve.evaluation_finite,
      `HodgeConjecture.DiagonalVertexCurve.chart_locallyQuasiFinite,
      `HodgeConjecture.DiagonalVertexCurve.curve_locallyQuasiFinite,
      `HodgeConjecture.DiagonalVertexCurve.curve_finite,
      `HodgeConjecture.ProjectiveLinePointTransport.reducedPointClass,
      `HodgeConjecture.ProjectiveLinePointTransport.residueDegree_one,
      `HodgeConjecture.ProjectiveLinePointTransport.image_dimension_zero,
      `HodgeConjecture.ProjectiveLinePointTransport.pushforward_point,
      `HodgeConjecture.ProjectiveLinePointTransport.image_point_class_eq,
      `HodgeConjecture.ProjectiveLinePointTransport.endpoint_classes,
      `HodgeConjecture.ToricVertexClasses.grading,
      `HodgeConjecture.ToricVertexClasses.point,
      `HodgeConjecture.ToricVertexClasses.point_degree,
      `HodgeConjecture.ToricVertexClasses.vertexClass,
      `HodgeConjecture.ToricVertexClasses.vertexClass_eq,
      `HodgeConjecture.ToricVertexClasses.vertexClass_transpose,
      `HodgeConjecture.ToricVertexClasses.realize,
      `HodgeConjecture.ToricVertexClasses.realize_edge,
      `HodgeConjecture.ToricVertexClasses.realize_residual,
      `HodgeConjecture.ToricVertexClasses.realize_cubic,
      `HodgeConjecture.ToricVertexClasses.realize_quadratic,
      `HodgeConjecture.SplitResidualProbes.signedProjection_reverseMap,
      `HodgeConjecture.SplitResidualProbes.signedProjection_flip,
      `HodgeConjecture.SplitResidualProbes.pairExchange,
      `HodgeConjecture.SplitResidualProbes.pairActionEquiv_exchange,
      `HodgeConjecture.SplitResidualProbes.pairExchange_fixed_iff,
      `HodgeConjecture.SplitResidualProbes.pairExchange_signedCorrespondence,
      `HodgeConjecture.DiagonalVertexCurve.intertwines,
      `HodgeConjecture.DiagonalVertexCurve.analytic,
      `HodgeConjecture.DiagonalVertexCurve.analytic_swap,
      `HodgeConjecture.DiagonalVertexCurve.pullback_swap,
      `HodgeConjecture.DiagonalVertexCurve.pullback_negative,
      `HodgeConjecture.GeometricHodge.corrected_reversal,
      `HodgeConjecture.GeometricHodge.at_iff_vertex_transfer,
      `HodgeConjecture.DiagonalToric.transpose_translation,
      `HodgeConjecture.ToricResidualExclusion.transposeFamily,
      `HodgeConjecture.ToricResidualExclusion.transposeFamily_labels,
      `HodgeConjecture.ToricResidualExclusion.transport_iff_swap,
      `HodgeConjecture.ToricResidualExclusion.no_transport_of_component,
      `HodgeConjecture.ToricResidualExclusion.exists_transport_iff_clopen,
      `HodgeConjecture.ExchangeReadings.pairs,
      `HodgeConjecture.ExchangeReadings.mem_pairs,
      `HodgeConjecture.ExchangeReadings.readings,
      `HodgeConjecture.ExchangeReadings.mem_readings,
      `HodgeConjecture.ExchangeReadings.sign_of_negative,
      `HodgeConjecture.ExchangeReadings.sign_of_equal,
      `HodgeConjecture.ExchangeReadings.realize_pair,
      `HodgeConjecture.ExchangeReadings.exists_lift,
      `HodgeConjecture.ExchangeReadings.add_half_defect,
      `HodgeConjecture.ExchangeReadings.negative_mod_iff,
      `HodgeConjecture.ExchangeReadings.negative_iff,
      `HodgeConjecture.ExchangeReadings.onePair,
      `HodgeConjecture.ExchangeReadings.onePair_apply,
      `HodgeConjecture.ExchangeReadings.realize_onePair,
      `HodgeConjecture.SplitResidualProbes.alternatingProjection,
      `HodgeConjecture.SplitResidualProbes.alternatingProjection_diagonal,
      `HodgeConjecture.SplitResidualProbes.alternatingProjection_quadratic,
      `HodgeConjecture.SplitResidualProbes.alternatingProjection_cubic,
      `HodgeConjecture.SplitResidualProbes.alternatingProjection_edge,
      `HodgeConjecture.SplitResidualProbes.reverseMap_alternatingProjection,
      `HodgeConjecture.SplitResidualProbes.alternatingProjection_reverseMap,
      `HodgeConjecture.SplitResidualProbes.signedProjection_alternatingProjection,
      `HodgeConjecture.SplitResidualProbes.alternatingProjection_idempotent,
      `HodgeConjecture.SplitResidualProbes.range_alternatingProjection,
      `HodgeConjecture.SplitResidualProbes.comp_alternatingProjection_eq_zero_iff,
      `HodgeConjecture.SplitResidualProbes.range_alternatingProjection_of_stable,
      `HodgeConjecture.SplitResidualProbes.alternatingCorrespondence,
      `HodgeConjecture.SplitResidualProbes.alternatingCorrespondence_idempotent,
      `HodgeConjecture.SplitResidualProbes.action_alternatingCorrespondence,
      `HodgeConjecture.SplitResidualProbes.pairExchange_alternatingCorrespondence,
      `HodgeConjecture.SplitResidualProbes.lift_alternating_iff,
      `HodgeConjecture.SplitResidualProbes.negative_of_reversal,
      `HodgeConjecture.SplitResidualProbes.exists_lift_alternating_iff,
      `HodgeConjecture.SplitResidualProbes.onePair_alternating,
      `HodgeConjecture.QuadricAlternatingLift.realize,
      `HodgeConjecture.QuadricAlternatingLift.vertical,
      `HodgeConjecture.QuadricAlternatingLift.vertical_reading,
      `HodgeConjecture.QuadricAlternatingLift.vertical_exchange,
      `HodgeConjecture.QuadricAlternatingLift.detect,
      `HodgeConjecture.QuadricAlternatingLift.representative,
      `HodgeConjecture.QuadricAlternatingLift.realize_representative,
      `HodgeConjecture.QuadricAlternatingLift.representative_push,
      `HodgeConjecture.QuadricAlternatingLift.representative_cubic,
      `HodgeConjecture.QuadricAlternatingLift.cubic_class,
      `HodgeConjecture.QuadricAlternatingLift.realize_alternating,
      `HodgeConjecture.QuadricAlternatingLift.representative_alternating,
      `HodgeConjecture.GeometricHodge.at_iff_quadratic_and_readings,
      `HodgeConjecture.GeometricHodge.at_iff_quadratic_and_alternating_lift,
      `HodgeConjecture.GeometricHodge.at_iff_vertex_of_onePair,
      `HodgeConjecture.SplitResidualProbes.double_difference,
      `HodgeConjecture.SplitResidualProbes.pairReading,
      `HodgeConjecture.SplitResidualProbes.symmetricReading,
      `HodgeConjecture.SplitResidualProbes.pairReading_apply,
      `HodgeConjecture.SplitResidualProbes.symmetricReading_apply,
      `HodgeConjecture.SplitResidualProbes.pairReading_diagonal,
      `HodgeConjecture.SplitResidualProbes.pairReading_reverse,
      `HodgeConjecture.SplitResidualProbes.symmetricReading_reverse,
      `HodgeConjecture.SplitResidualProbes.pairReading_cubic,
      `HodgeConjecture.SplitResidualProbes.symmetricReading_quadratic,
      `HodgeConjecture.SplitResidualProbes.pairReading_quadratic,
      `HodgeConjecture.SplitResidualProbes.symmetricReading_cubic,
      `HodgeConjecture.SplitResidualProbes.pairReading_zero_iff,
      `HodgeConjecture.SplitResidualProbes.symmetricReading_zero_iff,
      `HodgeConjecture.SplitResidualProbes.flipDifference,
      `HodgeConjecture.SplitResidualProbes.flipDifference_apply,
      `HodgeConjecture.SplitResidualProbes.extract_cubic,
      `HodgeConjecture.SplitResidualProbes.extract_quadratic,
      `HodgeConjecture.SplitResidualProbes.flipDifference_mem,
      `HodgeConjecture.SplitResidualProbes.cubic_mem_of_pairReading,
      `HodgeConjecture.SplitResidualProbes.quadratic_mem_of_symmetricReading,
      `HodgeConjecture.SplitResidualProbes.FullSample,
      `HodgeConjecture.SplitResidualProbes.exists_fullSample,
      `HodgeConjecture.SplitResidualProbes.le_iff_fullSample,
      `HodgeConjecture.SplitResidualProbes.stable_ker_signedProjection,
      `HodgeConjecture.SplitResidualProbes.fullSample_signedProjection,
      `HodgeConjecture.ToricDetection.recover,
      `HodgeConjecture.ToricDetection.exchange,
      `HodgeConjecture.ToricDetection.readings,
      `HodgeConjecture.ToricDetection.readings_apply,
      `HodgeConjecture.ToricDetection.recover_apply,
      `HodgeConjecture.ToricDetection.recover_section,
      `HodgeConjecture.ToricDetection.exchange_apply,
      `HodgeConjecture.ToricDetection.stable_kernel_iff,
      `HodgeConjecture.ToricDetection.recover_exchange,
      `HodgeConjecture.ToricDetection.readings_zero_iff,
      `HodgeConjecture.ToricDetection.readings_of_ne_zero,
      `HodgeConjecture.ToricDetection.coefficient_descends_iff,
      `HodgeConjecture.ToricDetection.exchange_twice,
      `HodgeConjecture.ToricDetection.readings_of_zero,
      `HodgeConjecture.QuadricPairReadings.conjugation_graph,
      `HodgeConjecture.QuadricPairReadings.diagonal_graph,
      `HodgeConjecture.QuadricPairReadings.betti_eq_iff,
      `HodgeConjecture.QuadricPairReadings.fixed_iff,
      `HodgeConjecture.QuadricPairReadings.specialize_iff,
      `HodgeConjecture.QuadricPairReadings.representative_eq,
      `HodgeConjecture.QuadricPairReadings.edge_readings,
      `HodgeConjecture.QuadricPairReadings.stable_kernel,
      `HodgeConjecture.QuadricPairReadings.exchange_eq,
      `HodgeConjecture.QuadricPairReadings.descended_reading,
      `HodgeConjecture.GeometricHodge.at_iff_toric_readings,
      `HodgeConjecture.GeometricHodge.at_iff_fullSample,
      `HodgeConjecture.GeometricHodge.exists_uniform_toric_test,
      `HodgeConjecture.GeometricHodge.at_iff_sample_differences,
      `HodgeConjecture.ToricTransport.flipMap,
      `HodgeConjecture.ToricTransport.Compatible,
      `HodgeConjecture.ToricTransport.compatible_of_squares,
      `HodgeConjecture.ToricTransport.sectionMap,
      `HodgeConjecture.ToricTransport.sectionMap_apply,
      `HodgeConjecture.ToricTransport.move,
      `HodgeConjecture.ToricTransport.move_apply,
      `HodgeConjecture.ToricTransport.move_natural,
      `HodgeConjecture.ToricTransport.stable_iff_move,
      `HodgeConjecture.ToricTransport.stable_of_compatible,
      `HodgeConjecture.ToricTransport.stable_iff_obstruction,
      `HodgeConjecture.ToricTransport.exists_compatible_iff,
      `HodgeConjecture.ToricTransport.differences,
      `HodgeConjecture.ToricTransport.quadraticLift,
      `HodgeConjecture.ToricTransport.cubicLift,
      `HodgeConjecture.ToricTransport.realize_differences,
      `HodgeConjecture.ToricTransport.realize_quadraticLift,
      `HodgeConjecture.ToricTransport.realize_cubicLift,
      `HodgeConjecture.ToricTransport.lifts_natural,
      `HodgeConjecture.ToricTransport.compatible_quotient_iff,
      `HodgeConjecture.QuadricAlgebraicActions.flip_eq_neg,
      `HodgeConjecture.QuadricAlgebraicActions.stable_residual,
      `HodgeConjecture.QuadricAlgebraicActions.edge_full,
      `HodgeConjecture.QuadricAlgebraicActions.betti_flip,
      `HodgeConjecture.QuadricAlgebraicActions.cycle_flip,
      `HodgeConjecture.QuadricAlgebraicActions.chow_flip,
      `HodgeConjecture.QuadricAlgebraicActions.betti_reverseMap,
      `HodgeConjecture.QuadricAlgebraicActions.cycle_reverseMap,
      `HodgeConjecture.QuadricAlgebraicActions.chow_reverseMap,
      `HodgeConjecture.QuadricAlgebraicActions.realize_flip,
      `HodgeConjecture.QuadricAlgebraicActions.realize_reverse,
      `HodgeConjecture.QuadricAlgebraicActions.cycle_edges,
      `HodgeConjecture.QuadricAlgebraicActions.cycle_quadratic,
      `HodgeConjecture.QuadricAlgebraicActions.cycle_cubic,
      `HodgeConjecture.QuadricSampleCycles.raw_actions,
      `HodgeConjecture.QuadricSampleCycles.chow_actions,
      `HodgeConjecture.QuadricSampleCycles.stable_preimage,
      `HodgeConjecture.QuadricSampleCycles.vertical_realizes,
      `HodgeConjecture.QuadricSampleCycles.sample_quadratic,
      `HodgeConjecture.QuadricSampleCycles.sample_cubic,
      `HodgeConjecture.QuadricSampleCycles.covers_of_vertical,
      `HodgeConjecture.ClopenReflection.rawProjector,
      `HodgeConjecture.ClopenReflection.raw,
      `HodgeConjecture.ClopenReflection.raw_involutive,
      `HodgeConjecture.ClopenReflection.chow,
      `HodgeConjecture.ClopenReflection.class_raw,
      `HodgeConjecture.ClopenReflection.chow_involutive,
      `HodgeConjecture.ClopenReflection.chow_restrict,
      `HodgeConjecture.ClopenReflection.chow_empty_complement,
      `HodgeConjecture.ClopenReflection.bettiProjector,
      `HodgeConjecture.ClopenReflection.bettiProjector_apply,
      `HodgeConjecture.ClopenReflection.betti,
      `HodgeConjecture.ClopenReflection.betti_involutive,
      `HodgeConjecture.ClopenReflection.betti_restrict,
      `HodgeConjecture.ClopenReflection.realize_chow,
      `HodgeConjecture.ClopenReflection.realize_raw,
      `HodgeConjecture.ClopenReflection.betti_mem_range_iff,
      `HodgeConjecture.InvolutionCycleClass.degree,
      `HodgeConjecture.InvolutionCycleClass.cyclePush,
      `HodgeConjecture.InvolutionCycleClass.cyclePush_involutive,
      `HodgeConjecture.InvolutionCycleClass.betti,
      `HodgeConjecture.InvolutionCycleClass.betti_involutive,
      `HodgeConjecture.InvolutionCycleClass.chowPush,
      `HodgeConjecture.InvolutionCycleClass.class_cyclePush,
      `HodgeConjecture.InvolutionCycleClass.chowPush_involutive,
      `HodgeConjecture.InvolutionCycleClass.chowPush_fundamentalClass,
      `HodgeConjecture.InvolutionCycleClass.commutes_iff,
      `HodgeConjecture.InvolutionCycleClass.ofGenerators_commutes_iff,
      `HodgeConjecture.InvolutionCycleClass.preimage_support,
      `HodgeConjecture.InvolutionCycleClass.ofResidues_commutes_iff,
      `HodgeConjecture.CycleOperators.actions,
      `HodgeConjecture.CycleOperators.class_apply,
      `HodgeConjecture.CycleOperators.realize_apply,
      `HodgeConjecture.CycleOperators.realize_raw,
      `HodgeConjecture.CycleOperators.mem_ker_class,
      `HodgeConjecture.CycleOperators.mem_range,
      `HodgeConjecture.CycleOperators.sq_eq_one,
      `HodgeConjecture.CycleOperators.ofClopen,
      `HodgeConjecture.CycleOperators.ofClopen_sq,
      `HodgeConjecture.CycleOperators.ofInvolution,
      `HodgeConjecture.CycleOperators.ofInvolution_sq,
      `HodgeConjecture.ToricTransport.OnProbes,
      `HodgeConjecture.ToricTransport.OnProbesMod,
      `HodgeConjecture.ToricTransport.mod_of_probes,
      `HodgeConjecture.ToricTransport.stable_of_probes_mod,
      `HodgeConjecture.ToricTransport.chow_compatible_of_probes,
      `HodgeConjecture.ToricTransport.raw_compatible_of_probes,
      `HodgeConjecture.ToricTransport.stable_of_probes,
      `HodgeConjecture.GeometricHodge.at_iff_operator_sample,
      `HodgeConjecture.GeometricHodge.at_iff_corrected_operator_sample,
      `HodgeConjecture.EndomorphismGraph.embedding,
      `HodgeConjecture.EndomorphismGraph.fst,
      `HodgeConjecture.EndomorphismGraph.snd,
      `HodgeConjecture.EndomorphismGraph.closed,
      `HodgeConjecture.EndomorphismGraph.sourceIso,
      `HodgeConjecture.EndomorphismGraph.support,
      `HodgeConjecture.EndomorphismGraph.support_eq_iff,
      `HodgeConjecture.EndomorphismGraph.degree,
      `HodgeConjecture.EndomorphismGraph.PairCycles,
      `HodgeConjecture.EndomorphismGraph.cycle,
      `HodgeConjecture.EndomorphismGraph.coefficient,
      `HodgeConjecture.EndomorphismGraph.coefficient_self,
      `HodgeConjecture.EndomorphismGraph.coefficient_other,
      `HodgeConjecture.EndomorphismGraph.cycle_deck,
      `HodgeConjecture.EndomorphismGraph.PairChow,
      `HodgeConjecture.EndomorphismGraph.chow,
      `HodgeConjecture.EndomorphismGraph.chow_deck,
      `HodgeConjecture.EndomorphismGraph.pair,
      `HodgeConjecture.EndomorphismGraph.pair_apply,
      `HodgeConjecture.EndomorphismGraph.evaluation_iff,
      `HodgeConjecture.EndomorphismGraph.quotient_iff,
      `HodgeConjecture.EndomorphismGraph.cycle_pair_injective,
      `HodgeConjecture.GraphProjectionDegree.value,
      `HodgeConjecture.GraphProjectionDegree.reading,
      `HodgeConjecture.GraphProjectionDegree.iso_value,
      `HodgeConjecture.GraphProjectionDegree.value_image,
      `HodgeConjecture.GraphProjectionDegree.degree_comp,
      `HodgeConjecture.GraphProjectionDegree.reading_image,
      `HodgeConjecture.GraphProjectionDegree.KillsPrincipal,
      `HodgeConjecture.GraphProjectionDegree.degree_principal,
      `HodgeConjecture.GraphProjectionDegree.killsPrincipal_iff_dominant,
      `HodgeConjecture.GraphProjectionDegree.descends_iff,
      `HodgeConjecture.GraphProjectionDegree.killsPrincipal_comp,
      `HodgeConjecture.GraphProjectionDegree.graph_leg,
      `HodgeConjecture.GraphProjectionDegree.graph_fst,
      `HodgeConjecture.GraphProjectionDegree.graph_snd_iso,
      `HodgeConjecture.GraphProjectionDegree.graph_snd_retraction,
      `HodgeConjecture.GraphProjectionDegree.reading_cycle,
      `HodgeConjecture.GraphProjectionDegree.independent_of_degrees,
      `HodgeConjecture.GraphProjectionDegree.killsPrincipal_snd,
      `HodgeConjecture.GraphProjectionDegree.independent_of_fst,
      `HodgeConjecture.QuadricExchangeGraph.f,
      `HodgeConjecture.QuadricExchangeGraph.exchange,
      `HodgeConjecture.QuadricExchangeGraph.exchange_hom,
      `HodgeConjecture.QuadricExchangeGraph.exchange_sq,
      `HodgeConjecture.QuadricExchangeGraph.exchange_ne_one,
      `HodgeConjecture.QuadricExchangeGraph.pair_locallyOfFiniteType,
      `HodgeConjecture.QuadricExchangeGraph.pair_isNoetherian,
      `HodgeConjecture.QuadricExchangeGraph.degree_two,
      `HodgeConjecture.QuadricExchangeGraph.diagonalCycle,
      `HodgeConjecture.QuadricExchangeGraph.exchangeCycle,
      `HodgeConjecture.QuadricExchangeGraph.diagonalClass,
      `HodgeConjecture.QuadricExchangeGraph.exchangeClass,
      `HodgeConjecture.QuadricExchangeGraph.class_diagonalCycle,
      `HodgeConjecture.QuadricExchangeGraph.class_exchangeCycle,
      `HodgeConjecture.QuadricExchangeGraph.generator_sq,
      `HodgeConjecture.QuadricExchangeGraph.generator_realizes,
      `HodgeConjecture.ToricTransport.incidenceProjector,
      `HodgeConjecture.ToricTransport.action_incidenceProjector,
      `HodgeConjecture.ToricTransport.incidence_entries,
      `HodgeConjecture.ToricTransport.incidenceProjector_idempotent,
      `HodgeConjecture.ToricTransport.flipCorrespondence,
      `HodgeConjecture.ToricTransport.flipCorrespondence_sq,
      `HodgeConjecture.ToricTransport.action_flipCorrespondence,
      `HodgeConjecture.ToricTransport.flipMap_reverse,
      `HodgeConjecture.ToricTransport.pairExchange_flipCorrespondence,
      `HodgeConjecture.ToricTransport.flip_signed_pair,
      `HodgeConjecture.ToricTransport.flip_not_in_exchange_span,
      `HodgeConjecture.ToricTransport.flip_not_scalar,
      `HodgeConjecture.QuadricRetraction.r,
      `HodgeConjecture.QuadricRetraction.r_over,
      `HodgeConjecture.QuadricRetraction.r_comp,
      `HodgeConjecture.QuadricRetraction.betti,
      `HodgeConjecture.QuadricRetraction.betti_apply,
      `HodgeConjecture.QuadricRetraction.betti_first,
      `HodgeConjecture.QuadricRetraction.betti_second,
      `HodgeConjecture.QuadricRetraction.betti_idempotent,
      `HodgeConjecture.QuadricRetraction.firstCoordinates,
      `HodgeConjecture.QuadricRetraction.firstCoordinates_section,
      `HodgeConjecture.QuadricRetraction.chow,
      `HodgeConjecture.QuadricRetraction.chow_section,
      `HodgeConjecture.QuadricRetraction.chow_idempotent,
      `HodgeConjecture.QuadricRetraction.realize_chow,
      `HodgeConjecture.QuadricRetraction.raw,
      `HodgeConjecture.QuadricRetraction.raw_section,
      `HodgeConjecture.QuadricRetraction.class_raw,
      `HodgeConjecture.QuadricRetraction.raw_idempotent,
      `HodgeConjecture.QuadricRetraction.projector,
      `HodgeConjecture.QuadricRetraction.projector_idempotent,
      `HodgeConjecture.QuadricRetraction.flip,
      `HodgeConjecture.QuadricRetraction.flip_sq,
      `HodgeConjecture.QuadricRetraction.flip_apply,
      `HodgeConjecture.QuadricRetraction.flip_first,
      `HodgeConjecture.QuadricRetraction.flip_second,
      `HodgeConjecture.QuadricRetraction.flip_nonscalar,
      `HodgeConjecture.QuadricIncidenceComparison.weights,
      `HodgeConjecture.QuadricIncidenceComparison.weights_apply,
      `HodgeConjecture.QuadricIncidenceComparison.weights_first,
      `HodgeConjecture.QuadricIncidenceComparison.weights_second,
      `HodgeConjecture.QuadricIncidenceComparison.weights_flip,
      `HodgeConjecture.QuadricIncidenceComparison.weights_mul,
      `HodgeConjecture.QuadricIncidenceComparison.weights_one,
      `HodgeConjecture.QuadricIncidenceComparison.comparison,
      `HodgeConjecture.QuadricIncidenceComparison.comparison_apply,
      `HodgeConjecture.QuadricIncidenceComparison.representative,
      `HodgeConjecture.QuadricIncidenceComparison.reversal,
      `HodgeConjecture.QuadricIncidenceComparison.weight,
      `HodgeConjecture.QuadricIncidenceComparison.operators,
      `HodgeConjecture.QuadricIncidenceComparison.operators_sq,
      `HodgeConjecture.QuadricIncidenceComparison.operators_commute,
      `HodgeConjecture.QuadricIncidenceComparison.reading_flip,
      `HodgeConjecture.QuadricIncidenceComparison.intertwines,
      `HodgeConjecture.QuadricIncidenceComparison.onProbes,
      `HodgeConjecture.QuadricIncidenceComparison.chow_flip,
      `HodgeConjecture.QuadricIncidenceComparison.at_first,
      `HodgeConjecture.QuadricIncidenceComparison.images,
      `HodgeConjecture.QuadricIncidenceComparison.covers,
      `HodgeConjecture.QuadricIncidenceComparison.beyond_reversal,
      `HodgeConjecture.QuadricGraphOperators.retraction_ne_id,
      `HodgeConjecture.QuadricGraphOperators.retractionCycle,
      `HodgeConjecture.QuadricGraphOperators.retractionClass,
      `HodgeConjecture.QuadricGraphOperators.class_retractionCycle,
      `HodgeConjecture.QuadricGraphOperators.raw_independent,
      `HodgeConjecture.QuadricGraphOperators.weightedCycle,
      `HodgeConjecture.QuadricGraphOperators.class_weightedCycle,
      `HodgeConjecture.QuadricGraphOperators.evaluate,
      `HodgeConjecture.QuadricGraphOperators.evaluate_weighted,
      `HodgeConjecture.QuadricGraphOperators.evaluate_reflection,
      `HodgeConjecture.QuadricGraphOperators.evaluate_product,
      `HodgeConjecture.QuadricGraphOperators.outside_swap_span,
      `HodgeConjecture.QuadricGraphOperators.betti_independent,
      `HodgeConjecture.QuadricGraphOperators.descent_iff,
      `HodgeConjecture.QuadricGraphOperators.descended_weighted,
      `HodgeConjecture.QuadricGraphOperators.byDegrees,
      `HodgeConjecture.QuadricGraphOperators.degrees_weighted,
      `HodgeConjecture.QuadricGraphOperators.degrees_agree,
      `HodgeConjecture.QuadricGraphOperators.degrees_descend_iff,
      `HodgeConjecture.QuadricGraphOperators.separated_of_fst,
      `HodgeConjecture.QuadricGraphOperators.graph_flip,
      `HodgeConjecture.GenericFiberDegree.degree_finitePushforward,
      `HodgeConjecture.GenericFiberDegree.principal_of_finite,
      `HodgeConjecture.GenericFiberDegree.dominant_iff,
      `HodgeConjecture.GenericFiberDegree.spread,
      `HodgeConjecture.GenericFiberDegree.ambientGenericPoint_spread,
      `HodgeConjecture.GenericFiberDegree.mem_range_spread,
      `HodgeConjecture.GenericFiberDegree.value_of_dominant,
      `HodgeConjecture.GenericFiberDegree.residue_degree,
      `HodgeConjecture.GenericFiberDegree.value_spread,
      `HodgeConjecture.GenericFiberDegree.restrict,
      `HodgeConjecture.GenericFiberDegree.restrict_apply,
      `HodgeConjecture.GenericFiberDegree.degree,
      `HodgeConjecture.GenericFiberDegree.degree_single,
      `HodgeConjecture.GenericFiberDegree.degree_restrict,
      `HodgeConjecture.GenericFiberDegree.PrincipalDegreeZero,
      `HodgeConjecture.GenericFiberDegree.restrict_principal,
      `HodgeConjecture.GenericFiberDegree.degree_principal_fiber,
      `HodgeConjecture.GenericFiberDegree.principal_iff_fiber,
      `HodgeConjecture.GenericFiberDegree.FiberTest,
      `HodgeConjecture.GenericFiberDegree.killsPrincipal_iff_fiber,
      `HodgeConjecture.GenericFiberDegree.degree_eq_weighted_sum,
      `HodgeConjecture.GenericFiberDegree.degree_principal_eq_finsum,
      `HodgeConjecture.GenericFiberDegree.projectiveLine_weighted_chart,
      `HodgeConjecture.GenericFiberDegree.projectiveLine_principal_degree,
      `HodgeConjecture.QuadricGenericFiber.product_degree,
      `HodgeConjecture.QuadricGenericFiber.product_dimension,
      `HodgeConjecture.QuadricGenericFiber.carrier_dimension,
      `HodgeConjecture.QuadricGenericFiber.fiber_dimension,
      `HodgeConjecture.QuadricGenericFiber.principal_of_projection,
      `HodgeConjecture.QuadricGenericFiber.principal_curve,
      `HodgeConjecture.QuadricGenericFiber.fiber_embedding,
      `HodgeConjecture.QuadricGenericFiber.killsPrincipal_fst,
      `HodgeConjecture.QuadricGenericFiber.killsPrincipal_snd,
      `HodgeConjecture.SchemeCycles.fiber_residueField_trdeg_add,
      `HodgeConjecture.SchemeCycles.fiber_point_height_add,
      `HodgeConjecture.SchemeCycles.genericFiber_dimension,
      `HodgeConjecture.SchemeCycles.fiberToSpecResidueField_isProper,
      `HodgeConjecture.SchemeCycles.fiberToSpecResidueField_locallyOfFiniteType,
      `HodgeConjecture.SchemeCycles.fiber_isNoetherian,
      `HodgeConjecture.SchemeCycles.genericPoint_mem_range_genericFiberι,
      `HodgeConjecture.SchemeCycles.genericFiberι_isDominant,
      `HodgeConjecture.SchemeCycles.genericFiber_irreducible,
      `HodgeConjecture.SchemeCycles.genericFiberι_genericPoint,
      `HodgeConjecture.SchemeCycles.genericFiber_isReduced,
      `HodgeConjecture.SchemeCycles.genericFiber_isIntegral,
      `HodgeConjecture.SchemeCycles.genericFiberι_functionFieldMap_isIso,
      `HodgeConjecture.SchemeCycles.flat_fromSpecResidueField_genericPoint,
      `HodgeConjecture.SchemeCycles.genericFiber_flat,
      `HodgeConjecture.SchemeCycles.genericFiber_stalkMap_isIso,
      `HodgeConjecture.SchemeCycles.genericFiber_stalkIso,
      `HodgeConjecture.SchemeCycles.genericFiber_stalkIso_hom,
      `HodgeConjecture.SchemeCycles.genericFiber_residueEquiv,
      `HodgeConjecture.SchemeCycles.genericFiber_residueEquiv_apply,
      `HodgeConjecture.SchemeCycles.isFinite_fiber_projection,
      `HodgeConjecture.SchemeCycles.isClosed_singleton_of_closed_coordinates,
      `HodgeConjecture.SchemeCycles.dominant_projectiveLineProduct_projection,
      `HodgeConjecture.ProjectiveLineCycles.residueFieldDegree_finiteDivisorPoint,
      `HodgeConjecture.ProjectiveLineCycles.residueFieldDegree_infinityDivisorPoint,
      `HodgeConjecture.SchemeCycles.isClosed_singleton_of_curve_ne_genericPoint,
      `HodgeConjecture.SchemeCycles.finite_of_curve_closed_notMem_genericPoint,
      `HodgeConjecture.SchemeCycles.isFinite_of_dominant_proper_curve,
      `HodgeConjecture.SchemeCycles.principalDivisor_apply_of_stalkIso,
      `HodgeConjecture.ProductFiber.square,
      `HodgeConjecture.ProductFiber.closed_fiber,
      `HodgeConjecture.ProjectiveLineBaseChange.chart,
      `HodgeConjecture.ProjectiveLineBaseChange.chart_square,
      `HodgeConjecture.ProjectiveLineBaseChange.overlap_compat,
      `HodgeConjecture.ProjectiveLineBaseChange.overlap_compat_reverse,
      `HodgeConjecture.ProjectiveLineBaseChange.mapWithCharts,
      `HodgeConjecture.ProjectiveLineBaseChange.map,
      `HodgeConjecture.ProjectiveLineBaseChange.xChart_map,
      `HodgeConjecture.ProjectiveLineBaseChange.yChart_map,
      `HodgeConjecture.ProjectiveLineBaseChange.preimage_xChart,
      `HodgeConjecture.ProjectiveLineBaseChange.preimage_yChart,
      `HodgeConjecture.ProjectiveLineBaseChange.xChart_square,
      `HodgeConjecture.ProjectiveLineBaseChange.yChart_square,
      `HodgeConjecture.ProjectiveLineBaseChange.square,
      `HodgeConjecture.QuadricGraphDescent.separated,
      `HodgeConjecture.QuadricGraphDescent.degrees_descend,
      `HodgeConjecture.QuadricGraphDescent.degrees,
      `HodgeConjecture.QuadricGraphDescent.degrees_class,
      `HodgeConjecture.QuadricGraphDescent.graphSection,
      `HodgeConjecture.QuadricGraphDescent.graphSection_apply,
      `HodgeConjecture.QuadricGraphDescent.degrees_section,
      `HodgeConjecture.QuadricGraphDescent.decompose,
      `HodgeConjecture.QuadricGraphDescent.byClass,
      `HodgeConjecture.QuadricGraphDescent.byClass_apply,
      `HodgeConjecture.QuadricGraphDescent.byClass_class,
      `HodgeConjecture.QuadricGraphDescent.byClass_weighted,
      `HodgeConjecture.QuadricGraphDescent.byClass_reflection,
      `HodgeConjecture.QuadricGraphDescent.class_flip,
      `HodgeConjecture.QuadricGraphDescent.degrees_automorphism,
      `HodgeConjecture.QuadricGraphDescent.exchange_difference_mem_ker,
      `HodgeConjecture.QuadricGraphDescent.byClass_exchange]
  for name in declarations do
    unless (env.find? name).isSome do
      throwError "Missing declaration {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms.toList do
      unless permitted.contains ax do
        throwError "Unexpected axiom {ax} in {name}"
  logInfo m!"PASS standard axiom boundary on {declarations.length} named declarations"

end
