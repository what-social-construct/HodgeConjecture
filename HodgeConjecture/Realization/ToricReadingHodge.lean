module

public import HodgeConjecture.Realization.Chow.ToricReadingDescent
public import HodgeConjecture.Realization.Chow.ToricSignedSample
public import HodgeConjecture.Realization.ToricAlternatingHodge
import Mathlib.Tactic.NormNum

/-!
# Toric readings and a single test class

Kernel stability supplies vector readings on the selected Betti image.
Separately, stability of the algebraic preimage makes any one sample
meeting every selected signed line sufficient. Without that stability
one can still test the double flip differences and their reversals.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GeometricHodge

open AlgebraicGeometry CategoryTheory SplitChowCorrespondence SplitResidualProbes
open SplitChowTranspose SplitResidualObstruction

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
local notation "A" => LinearMap.range cl

include hs hb ht hc

/-- Kernel stability supplies both the reversal and a detecting family
on the image. The remaining alternating input is availability of the
specified readings from Chow pairs. -/
theorem at_iff_toric_readings (hn : Stable K (U ⊓ LinearMap.ker L)) :
    At f d p cl ↔
      (∀ i j : I, i ≠ j → L (quadratic K i j) ∈ E → L (quadratic K i j) ∈ A) ∧
      (∀ i j : I, i ≠ j → L (cubic K i j) ∈ E →
        ToricDetection.readings K U L (L (cubic K i j)) ∈
          ExchangeReadings.readings cl (ToricDetection.exchange K U L) (Submodule.map L U)
            (ToricDetection.readings K U L)) := by
  have selected (i j : I) (hij : i ≠ j) (he : L (cubic K i j) ∈ E) : cubic K i j ∈ U := by
    refine ⟨?_, he⟩
    rw [residual_eq_span]
    exact Submodule.subset_span ⟨i,j,hij,.inr rfl⟩
  refine at_iff_quadratic_and_readings cl K L hs hb ht hc
    (ToricDetection.exchange K U L) (Submodule.map L U)
    (fun i j hij he ↦ ⟨_, selected i j hij he, rfl⟩) ?_ (ToricDetection.readings K U L)
    (fun _ hy ↦ (ToricDetection.readings_zero_iff K U L inf_le_left hs hn hy).mp)
  intro i j hij he
  rw [ToricDetection.exchange_apply K U L inf_le_left hn (selected i j hij he),
    reverse_cubic K hij, map_neg, add_neg_cancel]
  exact Submodule.zero_mem _

/-- With stable algebraic preimage, any sample with all selected
coefficients nonzero tests the target. No stability of ker L is used. -/
theorem at_iff_fullSample (hv : Stable K (U ⊓ Submodule.comap L A))
    {x : EndAlgebra K I} (hx : x ∈ U) (hfull : FullSample K U x) :
    At f d p cl ↔ ∃ a, cl a = L x := by
  refine ⟨fun h ↦ h _ hx.2, fun ha ↦ ?_⟩
  have h := (le_iff_fullSample K U (U ⊓ Submodule.comap L A) inf_le_left hs hv).mpr
    ⟨x, hx, ⟨hx, ha⟩, hfull⟩
  apply (at_iff_signed_probes cl K L hs hb ht hc).mpr
  intro z hz he
  apply (obstruction_eq_zero_iff K cl L z).mpr
  have hr : z ∈ residual K I := by
    rw [residual_eq_span]
    exact Submodule.subset_span hz
  exact (h (show z ∈ U from ⟨hr,he⟩)).2

omit hs hb ht hc in
/-- Choose one residual input even before L. The filtration section
may depend on L and is fixed before the cycle map is supplied. -/
theorem exists_uniform_toric_test :
    ∃ x ∈ residual K I, FullSample K (residual K I) x ∧
      ∀ J : EndAlgebra K I →ₗ[ℚ] Betti f p,
        let S := residual K I ⊓ Submodule.comap J E
        Stable K S →
        ∃ r, RestrictedVariations.SectionOn (filtrationReading f d p) r ((residual K I).map J) ∧
          ∀ (c : Chow f d p →ₗ[ℚ] Betti f p) (B' : Submodule ℚ (Betti f p)),
            B' ≤ LinearMap.range c → B' ≤ E → E ≤ B' ⊔ (residual K I).map J →
            Stable K (S ⊓ Submodule.comap J (LinearMap.range c)) →
            (At f d p c ↔
              ∃ a, c a = RestrictedVariations.correct (filtrationReading f d p) r (J x)) := by
  obtain ⟨x,hx,hfull⟩ := exists_fullSample K (residual K I)
  refine ⟨x,hx,hfull,?_⟩
  intro J S hS
  obtain ⟨r,hr,he⟩ := signed_correction_square K J hS
  refine ⟨r,hr,?_⟩
  intro c B' h₁ h₂ h₃ hv
  rw [he x hx, action_signedCorrespondence]
  have hm : signedProjection K S x ∈ S :=
    ((range_signedProjection_iff K S inf_le_left).mpr hS).le
      (LinearMap.mem_range_self (signedProjection K S) x)
  exact at_iff_fullSample c K J hS h₁ h₂ h₃ hv hm
    (fullSample_signedProjection K S inf_le_left hfull)

/-- Without assuming that the algebraic preimage is stable, test only
two classes for each unordered pair, obtained from a single sample. -/
theorem at_iff_sample_differences {x : EndAlgebra K I} (hx : x ∈ U) (hfull : FullSample K U x) :
    At f d p cl ↔ ∀ i j : I, i ≠ j →
      let y := flipDifference K i (flipDifference K j x)
      L y ∈ A ∧ L (reverseMap K y) ∈ A := by
  constructor
  · intro h i j _
    have hy := flipDifference_mem K hs (flipDifference_mem K hs hx j) i
    exact ⟨h _ hy.2, h _ (hs.2 _ hy).2⟩
  · intro h
    apply (at_iff_signed_probes cl K L hs hb ht hc).mpr
    intro z hz he
    have hr : z ∈ residual K I := by
      rw [residual_eq_span]
      exact Submodule.subset_span hz
    have hu : z ∈ U := ⟨hr,he⟩
    apply (obstruction_eq_zero_iff K cl L z).mpr
    obtain ⟨i,j,hij,rfl | rfl⟩ := hz
    · have ha := (LinearMap.range cl).add_mem (h i j hij).1 (h i j hij).2
      rw [← map_add, extract_quadratic K hij, map_smul, map_smul,
        Submodule.smul_mem_iff _ (by norm_num : (8 : ℚ) ≠ 0),
        Submodule.smul_mem_iff _ ((hfull i j hij).1 hu)] at ha
      exact ha
    · have ha := (LinearMap.range cl).sub_mem (h i j hij).1 (h i j hij).2
      rw [← map_sub, extract_cubic K hij, map_smul, map_smul,
        Submodule.smul_mem_iff _ (by norm_num : (8 : ℚ) ≠ 0),
        Submodule.smul_mem_iff _ ((hfull i j hij).2 hu)] at ha
      exact ha

end HodgeConjecture.GeometricHodge
