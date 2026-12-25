module

public import HodgeConjecture.Realization.Chow.ToricFixedVertex
public import HodgeConjecture.Realization.Chow.ToricSignedCorrespondence
public import HodgeConjecture.Realization.GeometricHodgeBridge
public import HodgeConjecture.Realization.RestrictedHodgeVariations
import Mathlib.Tactic.Abel

/-!
# Toric fixed loci for the signed Chow projector

When the inverse image of the Hodge subspace in the residual is stable,
the signed projector on the split pair scheme has the exact required
image after comparison. The fixed-locus argument then uses the original
support assignment, only on signed probes of Hodge type.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.RestrictedVariations

open LinearMap

/-- If P projects onto the preimage of the prescribed kernel inside R,
the section may be chosen to intertwine P and the correction on L(R). -/
theorem exists_compatible_section {k V H W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup H] [Module k H] [AddCommGroup W] [Module k W]
    (R : Submodule k V) (L : V →ₗ[k] H) (w : H →ₗ[k] W) (P : Module.End k V)
    (hp : IsIdempotentElem P) (hr : range P = R ⊓ (ker w).comap L) :
    ∃ r, SectionOn w r (R.map L) ∧ ∀ x ∈ R, correct w r (L x) = L (P x) := by
  obtain ⟨s, hs⟩ := exists_section (w.comp L) R
  let r := L.comp ((1 - P).comp s)
  have hP (x : V) : P x ∈ R ∧ w (L (P x)) = 0 :=
    hr.le (show P x ∈ range P from ⟨x, rfl⟩)
  have he (x : V) (hx : x ∈ R) : r (w (L x)) = L (x - P x) := by
    let y := s (w (L x))
    obtain ⟨hy, hwy⟩ := hs x hx
    have hxy : x - y ∈ range P := by
      rw [hr]
      refine ⟨R.sub_mem hx hy, ?_⟩
      change (w.comp L) (x - y) = 0
      rw [map_sub, sub_eq_zero]
      exact hwy.symm
    have hfix := (LinearMap.IsIdempotentElem.mem_range_iff hp).mp hxy
    rw [map_sub] at hfix
    change L (y - P y) = _
    apply congrArg L
    calc
      y - P y = (x - P x) - ((x - y) - (P x - P y)) := by abel
      _ = x - P x := by rw [hfix, sub_self, sub_zero]
  refine ⟨r, ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [he x hx]
    exact ⟨⟨_, R.sub_mem hx (hP x).1, rfl⟩, by rw [map_sub, map_sub, (hP x).2, sub_zero]⟩
  · intro x hx
    rw [correct_apply, he x hx, map_sub, sub_sub_cancel]

end HodgeConjecture.RestrictedVariations

namespace HodgeConjecture.ToricResidualExclusion

open AlgebraicGeometry CategoryTheory DiagonalToric ProjectiveToric DiagonalWeights
open SplitChowCorrespondence SplitResidualProbes SplitResidualObstruction

variable {I : Type} [Fintype I] [DecidableEq I] (K : Type) [Field K]
  {Z H : Type*} [AddCommGroup Z] [Module ℚ Z] [AddCommGroup H] [Module ℚ H]
  (cl : Z →ₗ[ℚ] H) (L : EndAlgebra K I →ₗ[ℚ] H)
  {Y : Scheme.{0}} (S : Support K cl L Y)

local notation "q" => obstruction K cl L

private theorem signed_image {x z : EndAlgebra K I} (ha : q x ≠ 0)
    (hz : z = x ∨ z = -x) :
    ∃ hb : q z ≠ 0, S.point _ hb = S.point _ ha := by
  rcases hz with rfl | rfl
  · exact ⟨ha, rfl⟩
  · simp only [map_neg]
    exact ⟨neg_ne_zero.mpr ha, S.neg _ ha⟩

theorem generator_fixed {x : EndAlgebra K I} (hx : x ∈ generators K I) (ha : q x ≠ 0) :
    ∀ t, S.point _ ha ≫ flipAction t = S.point _ ha := by
  have hr : x ∈ residual K I := by
    rw [residual_eq_span]
    exact Submodule.subset_span hx
  intro t
  obtain ⟨hb, he⟩ := signed_image K cl L S ha (generator_flip K hx t)
  exact (S.equivariant t x hr ha hb).trans he

variable [ConnectedSpace Y]

/-- The ordered vertex is determined by the surviving class. Its labels
need not be the original endpoints of the probe. -/
theorem generator_vertex {x : EndAlgebra K I} (hx : x ∈ generators K I) (ha : q x ≠ 0) :
    ∃! e : {p : I × I // p.1 ≠ p.2},
      S.point _ ha = (S.point _ ha ≫ structureMap weight ℚ) ≫ vertex ℚ e.property := by
  obtain ⟨i,j,hij,_⟩ := show x ∈ generators K I from hx
  let _ : Nontrivial I := ⟨i,j,hij⟩
  exact (fixed_iff_unique_vertex _).mp (generator_fixed K cl L S hx ha)

/-- The reversed probe has the same support map. Its image cannot meet
the transpose of the first image, even on a reducible connected source. -/
theorem generator_separated {x : EndAlgebra K I} (hx : x ∈ generators K I) (ha : q x ≠ 0) :
    ∃ hb : q (SplitChowTranspose.reverseMap K x) ≠ 0,
      Disjoint (locus K cl L S hb) (DiagonalToric.transpose ℚ '' locus K cl L S ha) := by
  obtain ⟨hb, he⟩ := signed_image K cl L S ha (generator_reverse K hx)
  refine ⟨hb, ?_⟩
  unfold locus
  rw [he, Set.disjoint_left]
  obtain ⟨i,j,hij,_⟩ := show x ∈ generators K I from hx
  let _ : Nontrivial I := ⟨i,j,hij⟩
  obtain ⟨a,b,hab,hu⟩ := one_arrow_on_closure (S.point _ ha) (generator_fixed K cl L S hx ha)
  rintro _ hz ⟨z, hz', rfl⟩
  obtain ⟨s,t,hst⟩ := exists_supported ℚ z
  have h₁ := hu z hz' s t hst
  have h₂ := hu _ hz t s ((supported_transpose ℚ z s t).mpr hst)
  exact hab (h₂.1.symm.trans h₁.2)

end HodgeConjecture.ToricResidualExclusion

namespace HodgeConjecture.GeometricHodge

open AlgebraicGeometry CategoryTheory DiagonalToric ProjectiveToric DiagonalWeights
open SplitChowCorrespondence SplitResidualProbes SplitResidualObstruction ToricResidualExclusion

variable {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)} {d p : ℕ}
  [SmoothOfRelativeDimension d f] [IsNoetherian X] [LocallyOfFiniteType f]
  (cl : Chow f d p →ₗ[ℚ] Betti f p) (K : Type) [Field K] {I : Type}
  [Fintype I] [DecidableEq I] (L : EndAlgebra K I →ₗ[ℚ] Betti f p)

local notation "E" => hodgeClasses f d p
local notation "U" => residual K I ⊓ Submodule.comap L (hodgeClasses f d p)

variable (hs : Stable K (residual K I ⊓ (hodgeClasses f d p).comap L))

omit [AlgebraicGeometry.IsNoetherian X] [LocallyOfFiniteType f] in
include hs in
/-- A projector on split Chow whose image under L is exactly the
intersection with the Hodge subspace. This requires no cycle map on X. -/
theorem signed_projector_image :
    (LinearMap.range (signedProjection K U)).map L = (residual K I).map L ⊓ E := by
  rw [(range_signedProjection_iff K U inf_le_left).mpr hs,
    ← Submodule.map_inf_eq_map_inf_comap]

omit [AlgebraicGeometry.IsNoetherian X] [LocallyOfFiniteType f] in
include hs in
/-- The correction can be chosen to commute with realization on the
entire residual. The section need not be unique outside the readings. -/
theorem signed_correction_square :
    ∃ r, RestrictedVariations.SectionOn (filtrationReading f d p) r ((residual K I).map L) ∧
      ∀ x ∈ residual K I, RestrictedVariations.correct (filtrationReading f d p) r (L x) =
        L (action K (signedCorrespondence K U) x) := by
  simp only [action_signedCorrespondence]
  apply RestrictedVariations.exists_compatible_section _ _ _ _ (signedProjection_idempotent K U)
  rw [ker_filtrationReading]
  exact (range_signedProjection_iff K U inf_le_left).mpr hs

variable {B : Submodule ℚ (Betti f p)}
  (hb : B ≤ LinearMap.range cl) (ht : B ≤ hodgeClasses f d p)
  (hc : hodgeClasses f d p ≤ B ⊔ (residual K I).map L)

include hs hb ht hc

/-- Only the image of the explicit Chow correspondence on pairs needs
algebraic representatives on X. -/
theorem at_iff_signed_correspondence :
    At f d p cl ↔ ∀ y : EndAlgebra K I, ∃ z,
      cl z = L (action K (signedCorrespondence K U) y) := by
  refine (RestrictedVariations.le_iff_of_cover hc hb ht).trans ?_
  rw [← signed_projector_image K L hs]
  simp only [action_signedCorrespondence]
  constructor
  · exact fun h y ↦ h ⟨_, ⟨y, rfl⟩, rfl⟩
  · rintro h _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact h y

theorem at_iff_signed_probes :
    At f d p cl ↔ ∀ x ∈ generators K I, L x ∈ E → obstruction K cl L x = 0 := by
  refine (RestrictedVariations.le_iff_of_cover hc hb ht).trans ?_
  rw [Submodule.map_inf_eq_map_inf_comap]
  constructor
  · intro h x hx he
    have hr : x ∈ residual K I := by
      rw [residual_eq_span]
      exact Submodule.subset_span hx
    exact (obstruction_eq_zero_iff K cl L x).mpr (h ⟨x, ⟨hr, he⟩, rfl⟩)
  · intro h
    have hz : U ≤ LinearMap.ker (obstruction K cl L) := by
      rw [stable_eq_span K (show U ≤ residual K I from inf_le_left) hs.1 hs.2]
      exact Submodule.span_le.mpr fun x hx ↦ h x hx.1 hx.2.2
    rintro _ ⟨x, hx, rfl⟩
    exact (obstruction_eq_zero_iff K cl L x).mp (hz hx)

variable {Y : Scheme.{0}} [ConnectedSpace Y] (S : ToricResidualExclusion.Support K cl L Y)

/-- A counterexample produces a signed Hodge probe, a unique vertex and
separation from the transposed locus. -/
theorem counterexample_forces_signed_vertex {α : Betti f p} (h : Counterexample cl α) :
    ∃ x ∈ generators K I, L x ∈ E ∧ ∃ ha : obstruction K cl L x ≠ 0,
      (∃! e : {p : I × I // p.1 ≠ p.2},
        S.point _ ha = (S.point _ ha ≫ structureMap weight ℚ) ≫ vertex ℚ e.property) ∧
      ∃ hr : obstruction K cl L (SplitChowTranspose.reverseMap K x) ≠ 0,
        Disjoint (locus K cl L S hr) (DiagonalToric.transpose ℚ '' locus K cl L S ha) := by
  by_contra hn
  have hAt : At f d p cl := by
    apply (at_iff_signed_probes cl K L hs hb ht hc).mpr
    intro x hx he
    by_contra ha
    exact hn ⟨x, hx, he, ha, generator_vertex K cl L S hx ha, generator_separated K cl L S hx ha⟩
  exact (at_iff_no_counterexample cl).mp hAt ⟨α, h⟩

/-- The intersection hypothesis concerns only signed probes of Hodge
type. No transport is required away from this subspace. -/
theorem at_of_signed_intersections
    (meet : ∀ x ∈ generators K I, L x ∈ E → ∀ (ha : obstruction K cl L x ≠ 0)
      (hr : obstruction K cl L (SplitChowTranspose.reverseMap K x) ≠ 0),
      ¬ Disjoint (locus K cl L S hr) (DiagonalToric.transpose ℚ '' locus K cl L S ha)) :
    At f d p cl := by
  apply (at_iff_no_counterexample cl).mpr
  rintro ⟨α, h⟩
  obtain ⟨x, hx, he, ha, _, hr, hd⟩ := counterexample_forces_signed_vertex cl K L hs hb ht hc S h
  exact meet x hx he ha hr hd

end HodgeConjecture.GeometricHodge
