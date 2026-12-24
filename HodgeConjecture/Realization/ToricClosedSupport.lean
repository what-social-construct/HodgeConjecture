module

public import HodgeConjecture.Realization.ToricResidueTarget
public import HodgeConjecture.Realization.SupportedSpan

/-!
# Testing the transfer on actual closed toric supports

Pull a rational Zariski locus back to the complex scheme and take its
vanishing ideal. For this closed immersion it is sufficient to span
the projected residues by supported cycle orientations modulo local
residues. This uses no smoothness assumption on the toric variety.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ToricSupportedComparison

open AlgebraicGeometry CategoryTheory SchemeCycles DiagonalToric DiagonalWeights
open ProjectiveToric AmbientCycleClass

variable {I : Type} [DecidableEq I]

abbrev toricBase (I : Type) [DecidableEq I] := structureMap (weight (I := I)) ℂ

/-- Use the reduced closed subscheme cut out by the preimage locus. -/
def supportIdeal {F : Set (variety ℚ I)} (hF : IsClosed F) :
    Scheme.IdealSheafData (variety ℂ I) :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨rationalProjection I ⁻¹' F, hF.preimage (rationalProjection I).continuous⟩

theorem over_eq_pointsOver {F : Set (variety ℚ I)} (hF : IsClosed F) :
    over F = pointsOver (toricBase I) (Set.range (supportIdeal hF).subschemeι.base) := by
  rw [Scheme.IdealSheafData.range_subschemeι, supportIdeal,
    Scheme.IdealSheafData.coe_support_vanishingIdeal]
  ext x
  constructor
  · intro hx
    exact ⟨default,hx⟩
  · rintro ⟨t,ht⟩
    have : Subsingleton (Spec (.of ℂ)) := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
    rw [Subsingleton.elim t default] at ht
    exact ht

theorem toric_noetherian (I : Type) [DecidableEq I] [Fintype I] :
    IsNoetherian (variety ℂ I) := by
  let _ : IsProper (toricBase I) := ProjectiveToric.proper weight ℂ
  let _ := QuasiCompact.compactSpace_of_compactSpace (toricBase I)
  exact { __ := LocallyOfFiniteType.isLocallyNoetherian (toricBase I) }

variable (δ : DimensionFunction (variety ℂ I)) (n : ℤ) (k : ℕ)
  (τ : Representatives (toricBase I) δ n (k + 1))

/-- The test concerns the projection to the first support. Neither
the full cohomology nor the full supported group has to be spanned. -/
def SpansProjectedResidues : Prop :=
  ∀ (F : Set (variety ℚ I)) (hF : IsClosed F)
    (B : Set (Point I)) (hB : IsClosed B) (hd : Disjoint (over F) B) b,
    SingularSupports.extension _ (over_eq_pointsOver hF).le (k + 1)
      (SingularSupports.residueOnLeft _ (isClosed_over hF) hB hd k b) ∈
        Submodule.span ℚ (Set.range (closedOrientation (toricBase I) δ n k τ
          (supportIdeal hF).subschemeι)) ⊔
        LinearMap.range (SingularSupports.residue _
          (pointsOver (toricBase I) (Set.range (supportIdeal hF).subschemeι.base)) k)

variable {Z H : Type*} [AddCommGroup Z] [Module ℚ Z] [AddCommGroup H] [Module ℚ H]
  (cl : Z →ₗ[ℚ] H) (P : Betti I (k + 1) →ₗ[ℚ] H)

attribute [local instance] toric_noetherian

/-- The cycle compatibility required of transfer is only on the given
toric Chow realization. No comparison with all toric cohomology is used. -/
theorem transfersResidues_of_span [Fintype I]
    (h : HasResidues (toricBase I) δ n k τ)
    (hP : LinearMap.range (P.comp (ofResidues (toricBase I) δ n k τ h)) ≤ LinearMap.range cl)
    (hs : SpansProjectedResidues δ n k τ) :
    TransfersResidues cl P := by
  rintro F hF B hB hd _ ⟨b,rfl⟩
  obtain ⟨c,hc⟩ := (representable_iff_span (toricBase I) δ n k τ (supportIdeal hF).subschemeι
    h _).mpr (hs F hF B hB hd b)
  have he := LinearMap.congr_fun
    (SingularSupports.extension_forget _ (over_eq_pointsOver hF).le (k + 1))
    (SingularSupports.residueOnLeft _ (isClosed_over hF) hB hd k b)
  apply hP
  exact ⟨_,congrArg P (hc.trans he)⟩

end HodgeConjecture.ToricSupportedComparison
