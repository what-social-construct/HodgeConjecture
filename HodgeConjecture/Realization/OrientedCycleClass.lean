module

public import HodgeConjecture.Realization.LocalCycleClass

/-!
# From a local orientation to the kernel of restriction

A normal coordinate identifies the relative group on one integral support
with the rationals. The unit fixes the orientation. A coordinate on the
regular stratum suffices when removal of the remaining closed subset
preserves the relative group. All assertions preceding descent are
independent of Chow groups and the Hodge filtration.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.AmbientCycleClass

open AlgebraicGeometry CategoryTheory SchemeCycles OpenCycleClass SingularSupports

variable {Y : Scheme.{0}} (f : Y ⟶ Spec (.of ℂ)) (δ : DimensionFunction Y)
  (n : ℤ) (m : ℕ)

/-- A normalized trace on cohomology supported on each integral generator. -/
abbrev Traces :=
  ∀ W : IntegralClosedSubscheme Y, supportDegree δ W = n →
    Supported _ (complexSupport f W) m ≃ₗ[ℚ] ℚ

/-- It suffices to compute a trace off a closed set of smaller dimension. -/
def traceOfRemoval (hm : LowerVanishing f δ n m) (hs : LowerVanishing f δ n (m + 1))
    (W : IntegralClosedSubscheme Y) (D : Set Y) (hc : IsClosed D)
    (hlt : ∀ y ∈ D, δ y < n) (hsub : D ⊆ W.val.support)
    (e : Supported _ (remaining _ (complexSupport f W) (pointsOver f D)) m ≃ₗ[ℚ] ℚ) :
    Supported _ (complexSupport f W) m ≃ₗ[ℚ] ℚ :=
  (removalEquiv _ _ _ (pointsOver_subset f W D hsub) m
    (hm D hc hlt) (hs D hc hlt)).trans e

def units (e : Traces f δ n m) : Representatives f δ n m :=
  fun W hW ↦ (e W hW).symm 1

/-- Restrict to singular simplices in the actual complement of W. -/
def away (W : IntegralClosedSubscheme Y) :=
  (RelativeCochains.restrictCohomology (boundary _ (complexSupport f W)) m).hom

theorem ker_away (e : Traces f δ n m)
    (W : IntegralClosedSubscheme Y) (hW : supportDegree δ W = n) :
    LinearMap.ker (away f m W) =
      Submodule.span ℚ {absolute f δ n m (units f δ n m e) W hW} := by
  have hex : LinearMap.range (forget _ (complexSupport f W) m) =
      LinearMap.ker (away f m W) :=
    (RelativeCochains.pairSequence_exact (boundary _ (complexSupport f W)) m).moduleCat_range_eq_ker
  rw [← hex]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨e W hW x, ?_⟩
    unfold absolute units
    erw [← map_smul, ← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
    rfl
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨units f δ n m e W hW, rfl⟩

section Descent

variable [IsNoetherian Y] (k : ℕ) (e : Traces f δ n (k + 1))
  (hm : LowerVanishing f δ n (k + 1))
  (hr : HasComponentResidues f δ n k (units f δ n (k + 1) e))

/-- Descent uses the componentwise principal-divisor residue equations. -/
def ofTraces : RationalChowGroup δ n →ₗ[ℚ] SchemeBetti.Cohomology f (k + 1) :=
  ofComponentResidues f δ n k (units f δ n (k + 1) e) hm hr

theorem ofTraces_respectsSupports :
    RespectsSupports f δ n (k + 1) (ofTraces f δ n k e hm hr) :=
  ofComponentResidues_respectsSupports f δ n k _ hm hr

theorem ofTraces_fundamentalClass (W : IntegralClosedSubscheme Y)
    (hW : supportDegree δ W = n) :
    ofTraces f δ n k e hm hr (fundamentalClass δ n W hW) =
      absolute f δ n (k + 1) (units f δ n (k + 1) e) W hW :=
  ofResidues_fundamentalClass f δ n k (units f δ n (k + 1) e)
    ((hasComponentResidues_iff f δ n k _ hm).mp hr) W hW

/-- Every class vanishing on this complement lifts on this very support.
The proof allows the absolute image of a relative generator to be zero. -/
theorem lift_away (W : IntegralClosedSubscheme Y) (hW : supportDegree δ W = n)
    (x : SchemeBetti.Cohomology f (k + 1)) (hx : away f (k + 1) W x = 0) :
    ∃ a : ℚ, ofTraces f δ n k e hm hr (a • fundamentalClass δ n W hW) = x := by
  change x ∈ LinearMap.ker (away f (k + 1) W) at hx
  rw [ker_away f δ n (k + 1) e W hW] at hx
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
  exact ⟨a, by rw [map_smul, ofTraces_fundamentalClass, ha]⟩

end Descent

end HodgeConjecture.AmbientCycleClass
