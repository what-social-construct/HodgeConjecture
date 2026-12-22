module

public import HodgeConjecture.Realization.Betti.SingularSupportsPullback
public import HodgeConjecture.Realization.Betti.RelativeExcision

@[expose] public section

/-!
# Extending a supported class across an exceptional subset

For C ⊆ F the three pairs (X,X∖C), (X,X∖F), (X∖C,X∖F) give a short
exact sequence of the original relative cochain complexes. Consequently
one vanishing group suffices to detect equality on X∖C, and two consecutive
vanishings give a unique extension from X∖C. The map is the native pullback.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.SingularSupports

open CategoryTheory HomologicalComplex SingularSubcomplexes Opposite Simplicial

section Triple

variable {S : SSet.{0}} {A B : S.Subcomplex} (h : A ≤ B)

theorem triple_zero :
    RelativeAdditivity.extension A B h ≫ RelativeExcision.restriction B A = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  exact φ.property

/-- Relative cochains for a nested pair of subcomplexes. -/
def triple : ShortComplex (CochainComplex (ModuleCat.{0} ℚ) ℕ) :=
  ShortComplex.mk (RelativeAdditivity.extension A B h)
    (RelativeExcision.restriction B A) (triple_zero h)

theorem triple_shortExact : (triple h).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  apply ModuleCat.shortComplex_shortExact
  · intro φ
    constructor
    · intro hz
      refine ⟨⟨φ.val, ?_⟩, rfl⟩
      exact congrArg Subtype.val hz
    · rintro ⟨ψ, rfl⟩
      exact Subtype.ext ψ.property
  · intro φ ψ he
    apply Subtype.ext
    exact congrArg (fun t : RelativeCochains.Cochain A n ↦ t.val) he
  · intro ψ
    have he := RelativeCochains.restriction_extension B n ψ.val
    refine ⟨⟨RelativeCochains.extension B n ψ.val, ?_⟩, Subtype.ext he⟩
    funext σ
    let t : B.toSSet.obj (op ⦋n⦌) := ⟨σ.val, h _ σ.property⟩
    exact (congrFun he t).trans
      (RelativeCochains.cochain_vanish _ n ψ ⟨t, σ.property⟩)

end Triple

variable (X : Type) [TopologicalSpace X] (F C : Set X)

/-- The support retained in the complement of the exceptional subset. -/
abbrev remaining := (Subtype.val : ↥(Cᶜ) → X) ⁻¹' F

/-- Pull back to the actual complement with its subtype topology. -/
def remove (m : ℕ) : Supported X F m →ₗ[ℚ] Supported ↥(Cᶜ) (remaining X F C) m :=
  SingularSupportsPullback.pullback (subsetInclusion (space X) Cᶜ)
    (Set.Subset.rfl : remaining X F C ⊆ remaining X F C) m

private def remainingIso :
    RelativeCochains.complex (RelativeUnion.localBoundary (boundary X C) (boundary X F)) ≅
      RelativeCochains.complex (boundary ↥(Cᶜ) (remaining X F C)) :=
  RelativeCochains.pullbackIso (subsetSingularIso (space X) Cᶜ).symm rfl

private theorem remove_factor (m : ℕ) :
    remove X F C m =
      (homologyMapIso (remainingIso X F C) m).toLinearEquiv.toLinearMap.comp
        (homologyMap (RelativeExcision.restriction (boundary X C) (boundary X F)) m).hom := by
  unfold remove SingularSupportsPullback.pullback
  change _ = (homologyMap (RelativeExcision.restriction (boundary X C) (boundary X F)) m ≫
    homologyMap (remainingIso X F C).hom m).hom
  rw [← homologyMap_comp]
  congr 2

private theorem smallerBoundary (h : C ⊆ F) : boundary X F ≤ boundary X C := by
  intro n σ hσ t hc
  exact hσ t (h hc)

theorem range_extension_eq_ker_remove (h : C ⊆ F) (m : ℕ) :
    LinearMap.range (extension X h m) = LinearMap.ker (remove X F C m) := by
  rw [remove_factor, LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr (LinearEquiv.injective _))]
  exact ((triple_shortExact (smallerBoundary X F C h)).homology_exact₂ m).moduleCat_range_eq_ker

theorem remove_injective (h : C ⊆ F) (m : ℕ) (hm : Subsingleton (Supported X C m)) :
    Function.Injective (remove X F C m) := by
  rw [remove_factor]
  apply (LinearEquiv.injective _).comp
  apply (ModuleCat.mono_iff_injective _).mp
  apply ((triple_shortExact (smallerBoundary X F C h)).homology_exact₂ m).mono_g
  exact (ModuleCat.isZero_iff_subsingleton.mpr hm).eq_of_src _ _

theorem remove_surjective (h : C ⊆ F) (m : ℕ) (hm : Subsingleton (Supported X C (m + 1))) :
    Function.Surjective (remove X F C m) := by
  rw [remove_factor]
  apply (LinearEquiv.surjective _).comp
  apply (ModuleCat.epi_iff_surjective _).mp
  apply ((triple_shortExact (smallerBoundary X F C h)).homology_exact₃ m (m + 1) (by simp)).epi_f
  exact (ModuleCat.isZero_iff_subsingleton.mpr hm).eq_of_tgt _ _

/-- A supported class on the remaining stratum extends uniquely across C
under two specified vanishings, with no hypothesis on absolute cohomology. -/
def removalEquiv (h : C ⊆ F) (m : ℕ)
    (hm : Subsingleton (Supported X C m)) (hs : Subsingleton (Supported X C (m + 1))) :
    Supported X F m ≃ₗ[ℚ] Supported ↥(Cᶜ) (remaining X F C) m :=
  LinearEquiv.ofBijective (remove X F C m)
    ⟨remove_injective X F C h m hm, remove_surjective X F C h m hs⟩

end HodgeConjecture.SingularSupports

end
