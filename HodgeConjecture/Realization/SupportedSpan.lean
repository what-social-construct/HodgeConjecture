module

public import HodgeConjecture.Realization.LocalCycleClass

@[expose] public section

/-!
# Which classes vanishing on an open come from cycles on its complement?

For the constructed Betti realization, the exact test on a relative lift
is membership in the span of the closed generators modulo complement
boundaries. This avoids a basis or independence assumption on their lifts.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.AmbientCycleClass

open AlgebraicGeometry CategoryTheory SchemeCycles OpenCycleClass SingularSupports

variable {Y Z U : Scheme.{0}} (p : Y ⟶ Spec (.of ℂ)) (δ : DimensionFunction Y)
  (n : ℤ) (k : ℕ) (τ : Representatives p δ n (k + 1)) (i : Z ⟶ Y) [IsClosedImmersion i]

theorem closedImage_support_subset (W : IntegralClosedSubscheme Z) :
    complexSupport p (closedImageSubscheme i W) ⊆ pointsOver p (Set.range i.base) := by
  have hh : ((closedImageSubscheme i W).val.support : Set Y) ⊆ Set.range i.base := by
    rw [← (ambientGenericPoint_isGenericPoint (closedImageSubscheme i W)).def,
      ambientGenericPoint_closedImageSubscheme]
    exact closure_minimal (Set.singleton_subset_iff.mpr (Set.mem_range_self _))
      i.isClosedEmbedding.isClosed_range
  rintro x ⟨t, ht⟩
  exact ⟨t, hh ht⟩

/-- Extend the chosen orientation from a single closed image to the full support. -/
def closedOrientation
    (W : {W : IntegralClosedSubscheme Z // supportDegree (δ.comapClosedImmersion i) W = n}) :
    Supported _ (pointsOver p (Set.range i.base)) (k + 1) :=
  extension _ (closedImage_support_subset p i W.val) (k + 1)
    (τ (closedImageSubscheme i W.val)
      ((supportDegree_comapClosedImmersion δ i W.val).symm.trans W.property))

variable [IsNoetherian Y] (h : HasResidues p δ n k τ)

/-- Compute the absolute realization of every closed cycle from the chosen orientations. -/
theorem closed_cycle_formula (c : cyclesOfDegree ℚ (δ.comapClosedImmersion i) n) :
    ofResidues p δ n k τ h (rationalClassMap δ n
      (gradedClosedImmersionPushforwardWithCoefficients ℚ (δ.comapClosedImmersion i) δ i
        (fun W ↦ (supportDegree_comapClosedImmersion δ i W).symm) n c)) =
    forget _ (pointsOver p (Set.range i.base)) (k + 1)
      (Finsupp.linearCombination ℚ (closedOrientation p δ n k τ i)
        (coefficients (δ.comapClosedImmersion i) n c)) := by
  let e := (coefficients (δ.comapClosedImmersion i) n).symm
  let j := gradedClosedImmersionPushforwardWithCoefficients ℚ (δ.comapClosedImmersion i) δ i
    (fun W ↦ (supportDegree_comapClosedImmersion δ i W).symm) n
  let a := (ofResidues p δ n k τ h).comp ((rationalClassMap δ n).comp j)
  let b := (forget _ (pointsOver p (Set.range i.base)) (k + 1)).comp
    (Finsupp.linearCombination ℚ (closedOrientation p δ n k τ i))
  have he : a.comp e.toLinearMap = b := by
    apply Finsupp.lhom_ext'
    intro W
    apply LinearMap.ext_ring
    have hw : j (e (Finsupp.single W 1)) =
        ⟨fundamentalCycle ℚ (closedImageSubscheme i W.val),
          fundamentalCycle_mem_cyclesOfDegree ℚ δ n _
            ((supportDegree_comapClosedImmersion δ i W.val).symm.trans W.property)⟩ := by
      apply Subtype.ext
      change closedImmersionPushforward ℚ i (e (Finsupp.single W 1)).val = _
      rw [show (e (Finsupp.single W 1)).val = fundamentalCycle ℚ W.val from
        Finsupp.supportedEquivFinsupp_symm_single _ W 1]
      exact closedImmersionPushforward_fundamentalCycle i ℚ _
    change ofResidues p δ n k τ h (rationalClassMap δ n (j (e (Finsupp.single W 1)))) =
      b (Finsupp.single W 1)
    rw [hw]
    unfold b
    rw [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul]
    exact (ofResidues_fundamentalClass p δ n k τ h _ _).trans
      (LinearMap.congr_fun (extension_forget _ (closedImage_support_subset p i W.val)
        (k + 1)) _).symm
  change a c = b (e.symm c)
  rw [← he]
  exact congrArg a (e.apply_symm_apply c).symm

/-- For an individual relative lift, the only ambiguity is an actual
boundary. A basis of the supported group is unnecessary. -/
theorem representable_iff_span (γ : Supported _ (pointsOver p (Set.range i.base)) (k + 1)) :
    (∃ c : cyclesOfDegree ℚ (δ.comapClosedImmersion i) n,
      ofResidues p δ n k τ h (rationalClassMap δ n
        (gradedClosedImmersionPushforwardWithCoefficients ℚ (δ.comapClosedImmersion i) δ i
          (fun W ↦ (supportDegree_comapClosedImmersion δ i W).symm) n c)) =
        forget _ _ (k + 1) γ) ↔
      γ ∈ Submodule.span ℚ (Set.range (closedOrientation p δ n k τ i)) ⊔
        LinearMap.range (residue _ (pointsOver p (Set.range i.base)) k) := by
  rw [← Finsupp.range_linearCombination, Submodule.mem_sup]
  constructor
  · rintro ⟨c, hc⟩
    rw [closed_cycle_formula] at hc
    let l := coefficients (δ.comapClosedImmersion i) n c
    let t := Finsupp.linearCombination ℚ (closedOrientation p δ n k τ i) l
    refine ⟨t, ⟨l, rfl⟩, γ - t, ?_, add_sub_cancel _ _⟩
    apply (exists_residue_iff _ _ _ _).mpr
    rw [map_sub, sub_eq_zero]
    exact hc.symm
  · rintro ⟨_, ⟨l, rfl⟩, z, hz, rfl⟩
    refine ⟨(coefficients (δ.comapClosedImmersion i) n).symm l, ?_⟩
    rw [closed_cycle_formula, LinearEquiv.apply_symm_apply, map_add,
      (exists_residue_iff _ _ _ z).mp hz, add_zero]

variable (j : U ⟶ Y) [IsOpenImmersion j] (hc : Set.range i.base = (Set.range j.base)ᶜ)

include hc in
omit [AlgebraicGeometry.IsNoetherian Y] [IsClosedImmersion i] in
theorem exists_closed_lift_iff (m : ℕ) (α : SchemeBetti.Cohomology p m) :
    (∃ γ, forget _ (pointsOver p (Set.range i.base)) m γ = α) ↔
      SchemeBetti.pullback (y := p) j rfl m α = 0 := by
  have hr : Set.range (SchemeBetti.map (y := p) j rfl) =
      (pointsOver p (Set.range i.base))ᶜ := by
    change Set.range (Scheme.ComplexPoints.map (y' := p) j rfl) = _
    rw [Scheme.ComplexPoints.range_map_of_isOpenImmersion, hc]
    ext x
    change x.Mem j.opensRange ↔ ¬ ∃ t : Spec (.of ℂ), x.hom.base t ∉ Set.range j.base
    constructor
    · rintro hx ⟨t, ht⟩
      exact ht ((Scheme.ComplexPoints.mem_iff t).mp hx)
    · intro hx
      obtain ⟨t⟩ : Nonempty (Spec (.of ℂ)) := inferInstance
      exact (Scheme.ComplexPoints.mem_iff t).mpr (Classical.byContradiction fun hn ↦ hx ⟨t, hn⟩)
  exact exists_forget_iff_pullback_eq_zero (SchemeBetti.map (y := p) j rfl)
    (Scheme.ComplexPoints.isOpenEmbedding_map_of_isOpenImmersion j rfl) _ hr m α

include hc in
/-- A sharp replacement for a basis comparison. All classes vanishing
on the complementary open are represented by closed cycles exactly when
the supported orientations span modulo complement boundaries. -/
theorem vanishing_criterion_iff_span :
    (∀ α : SchemeBetti.Cohomology p (k + 1),
      SchemeBetti.pullback (y := p) j rfl (k + 1) α = 0 ↔
        ∃ c : cyclesOfDegree ℚ (δ.comapClosedImmersion i) n,
          ofResidues p δ n k τ h (rationalClassMap δ n
            (gradedClosedImmersionPushforwardWithCoefficients ℚ (δ.comapClosedImmersion i) δ i
              (fun W ↦ (supportDegree_comapClosedImmersion δ i W).symm) n c)) = α) ↔
    Submodule.span ℚ (Set.range (closedOrientation p δ n k τ i)) ⊔
      LinearMap.range (residue _ (pointsOver p (Set.range i.base)) k) = ⊤ := by
  constructor
  · intro ha
    apply top_unique
    intro γ _
    apply (representable_iff_span p δ n k τ i h γ).mp
    apply (ha _).mp
    exact (exists_closed_lift_iff p i j hc _ _).mp ⟨γ, rfl⟩
  · intro ht α
    rw [← exists_closed_lift_iff p i j hc]
    constructor
    · rintro ⟨γ, rfl⟩
      apply (representable_iff_span p δ n k τ i h γ).mpr
      rw [ht]
      trivial
    · rintro ⟨c, rfl⟩
      exact ⟨_, (closed_cycle_formula p δ n k τ i h c).symm⟩

end HodgeConjecture.AmbientCycleClass

end
