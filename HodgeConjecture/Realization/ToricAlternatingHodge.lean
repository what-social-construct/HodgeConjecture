module

public import HodgeConjecture.Realization.Chow.ToricAlternatingLift
public import HodgeConjecture.Realization.ToricVertexTransport

/-!
# Separating the two signs in the Hodge target

A test detecting the moving component reduces the selected cubics to
readings of exchange-compatible Chow pairs. For a scalar test, one
pair with nonzero reading leaves only the selected quadratics to compare
with the toric vertex.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GeometricHodge

open AlgebraicGeometry CategoryTheory SchemeCycles ToricVertexClasses
open SplitChowCorrespondence SplitResidualProbes SplitResidualObstruction ExchangeReadings

variable {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)} {d p : ℕ}
  [SmoothOfRelativeDimension d f] [IsNoetherian X] [LocallyOfFiniteType f]
  (cl : Chow f d p →ₗ[ℚ] Betti f p) (K : Type) [Field K] {I : Type}
  [Fintype I] [DecidableEq I] (L : EndAlgebra K I →ₗ[ℚ] Betti f p)
  (hs : Stable K (residual K I ⊓ (hodgeClasses f d p).comap L))
  {B : Submodule ℚ (Betti f p)}
  (hb : B ≤ LinearMap.range cl) (ht : B ≤ hodgeClasses f d p)
  (hc : hodgeClasses f d p ≤ B ⊔ (residual K I).map L)

local notation "E" => hodgeClasses f d p
local notation "U" => residual K I ⊓ Submodule.comap L (hodgeClasses f d p)

variable (T : Module.End ℚ (Betti f p)) (D : Submodule ℚ (Betti f p))
  (domain : ∀ i j : I, i ≠ j → L (cubic K i j) ∈ hodgeClasses f d p → L (cubic K i j) ∈ D)
  (defect : ∀ i j : I, i ≠ j → L (cubic K i j) ∈ hodgeClasses f d p →
    L (cubic K i j) + T (L (cubic K i j)) ∈ LinearMap.range cl)
  (negative : ∀ i j : I, i ≠ j → L (cubic K i j) ∈ hodgeClasses f d p →
    T (L (cubic K i j)) = -L (cubic K i j))
  {W : Type*} [AddCommGroup W] [Module ℚ W] (w : Betti f p →ₗ[ℚ] W)
  (detect : ∀ x ∈ D, w x = 0 → T x = x)

include hs hb ht hc domain

include detect defect in
/-- The cubic test uses only readings of classes in D. Neither ordered
edge is required to have Hodge type. -/
theorem at_iff_quadratic_and_readings :
    At f d p cl ↔
      (∀ i j : I, i ≠ j → L (quadratic K i j) ∈ E → L (quadratic K i j) ∈ LinearMap.range cl) ∧
      (∀ i j : I, i ≠ j → L (cubic K i j) ∈ E → w (L (cubic K i j)) ∈ readings cl T D w) := by
  have he (i j : I) (hij : i ≠ j) (h : L (cubic K i j) ∈ E) :=
    negative_mod_iff cl T D w detect (domain i j hij h) (defect i j hij h)
  constructor
  · intro h
    exact ⟨fun _ _ _ hq ↦ h _ hq, fun i j hij hu ↦ (he i j hij hu).mp (h _ hu)⟩
  · rintro ⟨hq, hr⟩
    apply (at_iff_signed_probes cl K L hs hb ht hc).mpr
    rintro x ⟨i,j,hij,rfl | rfl⟩ h <;> rw [obstruction_eq_zero_iff]
    · exact hq i j hij h
    · exact (he i j hij h).mpr (hr i j hij h)

include detect negative in
/-- Under exact anti-invariance the same linear choice of Chow representatives works on the whole
image of the alternating correspondence. -/
theorem at_iff_quadratic_and_alternating_lift :
    At f d p cl ↔
      (∀ i j : I, i ≠ j → L (quadratic K i j) ∈ E → L (quadratic K i j) ∈ LinearMap.range cl) ∧
      (∃ s : W →ₗ[ℚ] Chow f d p, ∀ x, cl (s (w (L (action K (alternatingCorrespondence K U) x)))) =
        L (action K (alternatingCorrespondence K U) x)) := by
  have hd (i j : I) (hij : i ≠ j) (h : L (cubic K i j) ∈ E) :
      L (cubic K i j) + T (L (cubic K i j)) ∈ LinearMap.range cl := by
    rw [negative i j hij h, add_neg_cancel]
    exact Submodule.zero_mem _
  rw [at_iff_quadratic_and_readings cl K L hs hb ht hc T D domain hd w detect,
    exists_lift_alternating_iff K U cl L T D (fun i j hij h ↦ domain i j hij h.2)
      (fun i j hij h ↦ negative i j hij h.2) w detect]
  refine and_congr_right fun _ ↦ ⟨fun h i j hij hu ↦ h i j hij hu.2, ?_⟩
  intro h i j hij he
  refine h i j hij ⟨?_, he⟩
  rw [residual_eq_span]
  exact Submodule.subset_span ⟨i,j,hij,.inr rfl⟩

attribute [local instance] ToricSupportedComparison.toric_noetherian

include defect in
/-- One normalized pair supplies the sign component. Correct the defect
by half an algebraic class. Only quadratics require vertex comparison. -/
theorem at_iff_vertex_of_onePair
    (ℓ : Betti f p →ₗ[ℚ] ℚ) (hℓ : ∀ x ∈ D, ℓ x = 0 → T x = x)
    {a b : Chow f d p} (ha : cl a ∈ D) (hex : cl b = T (cl a)) (hne : ℓ (cl a) ≠ 0)
    {u v : I} (huv : u ≠ v)
    (P : RationalChowGroup (ToricVertexClasses.grading I) 0 →ₗ[ℚ] Betti f p)
    (compare : ∀ i j : I, i ≠ j → L (quadratic K i j) ∈ E →
      L (quadratic K i j) - P (ToricVertexClasses.realize K (quadratic K i j)) ∈
        LinearMap.range cl) :
    At f d p cl ↔
      ((∃ i j : I, i ≠ j ∧ L (quadratic K i j) ∈ E) →
        P (vertexClass huv) ∈ LinearMap.range cl) := by
  apply at_iff_vertex_transfer cl K L hs hb ht hc huv P
  rintro x ⟨i,j,hij,rfl | rfl⟩ he
  · exact compare i j hij he
  · rw [realize_cubic hij K, map_zero, sub_zero]
    obtain ⟨c, hc'⟩ := defect i j hij he
    exact ⟨_, add_half_defect cl T (realize_onePair cl T D ℓ hℓ ha hex hne
      (domain i j hij he)) hc'⟩

end HodgeConjecture.GeometricHodge
