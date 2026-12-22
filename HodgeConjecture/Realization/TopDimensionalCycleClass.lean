module

public import HodgeConjecture.Realization.AmbientCycleClass
public import HodgeConjecture.Realization.Betti.SingularDegreeZeroNaturality

@[expose] public section

/-!
# The top-dimensional Betti cycle class

In generic degree the normalized class of an integral component is the
indicator of its complex points. This gives a singular zero-cocycle exactly
when membership is constant along paths. The condition holds when the
components are open, in particular on any irreducible scheme. At a bound
for the dimension function there are no principal relation carriers.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.TopDimensionalCycleClass

open AlgebraicGeometry CategoryTheory SchemeCycles OpenCycleClass

variable {Y : Scheme.{0}} (p : Y ⟶ Spec (.of ℂ))

/-- The exact topological condition for the indicator to be a singular
zero-cocycle. No connectedness of the complex points is presumed. -/
def PathStable (δ : DimensionFunction Y) (n : ℤ) : Prop :=
  ∀ W : IntegralClosedSubscheme Y, supportDegree δ W = n →
    ∀ {x y : Scheme.ComplexPoints p}, Joined x y →
      (x ∈ complexSupport p W ↔ y ∈ complexSupport p W)

variable (δ : DimensionFunction Y) (n : ℤ)

/-- Openness of the degree-`n` supports is a sufficient algebraic test. -/
theorem pathStable_of_open (ho : ∀ W : IntegralClosedSubscheme Y, supportDegree δ W = n →
    IsOpen (W.val.support : Set Y)) : PathStable p δ n := by
  intro W hW x y hxy
  let O : Y.Opens := ⟨_, ho W hW⟩
  have he : complexSupport p W = {x : Scheme.ComplexPoints p | x.Mem O} := by
    ext z
    constructor
    · rintro ⟨t, ht⟩
      exact (Scheme.ComplexPoints.mem_iff t).mpr ht
    · intro hz
      obtain ⟨t⟩ : Nonempty (Spec (.of ℂ)) := inferInstance
      exact ⟨t, (Scheme.ComplexPoints.mem_iff t).mp hz⟩
  have hc : IsClopen (complexSupport p W) := ⟨AmbientCycleClass.isClosed_complexSupport p W,
    he.symm ▸ Scheme.ComplexPoints.isOpen_setOf_mem O⟩
  let γ := hxy.somePath
  have key : γ 0 ∈ complexSupport p W ↔ γ 1 ∈ complexSupport p W := by
    change (0 : unitInterval) ∈ γ ⁻¹' complexSupport p W ↔
      (1 : unitInterval) ∈ γ ⁻¹' complexSupport p W
    rcases isClopen_iff.mp (hc.preimage γ.continuous) with h | h <;> simp [h]
  simpa using key

/-- The characteristic function on singular zero-simplices, viewed as a zero-cocycle. -/
def indicatorCocycle (W : IntegralClosedSubscheme Y)
    (h : ∀ {x y : Scheme.ComplexPoints p}, Joined x y →
      (x ∈ complexSupport p W ↔ y ∈ complexSupport p W)) :
    SingularDegreeZero.H0 (Scheme.ComplexPoints p) := by
  let φ := (complexSupport p W).indicator (fun _ ↦ (1 : ℚ))
  refine ⟨fun σ ↦ φ (σ default), (SingularDegreeZero.mem_kernel_iff _ _).mpr ?_⟩
  intro γ
  have he (x y : Scheme.ComplexPoints p) (hj : Joined x y) : φ x = φ y := by
    unfold φ
    by_cases hx : x ∈ complexSupport p W
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((h hj).mp hx)]
    · rw [Set.indicator_of_notMem hx,
        Set.indicator_of_notMem (mt (h hj).mpr hx)]
  exact he _ _ ((PathConnectedSpace.joined _ _).map γ.continuous)

variable [IsNoetherian Y]

/-- A normalized class takes value one on the given component and zero
at every complex point outside it. -/
def Normalized (L : RationalChowGroup δ n →ₗ[ℚ] SchemeBetti.Cohomology p 0) : Prop :=
  ∀ W hW, SingularDegreeZero.eval _ ((SingularCochains.cohomologyZeroIso _).hom
    (L (fundamentalClass δ n W hW))) =
    (complexSupport p W).indicator (fun _ ↦ (1 : ℚ))

variable {p δ n} {L M : RationalChowGroup δ n →ₗ[ℚ] SchemeBetti.Cohomology p 0}

theorem Normalized.unique (hL : Normalized p δ n L) (hM : Normalized p δ n M) : L = M := by
  apply OpenCycleClass.ext
  intro W hW
  apply (SingularCochains.cohomologyZeroIso _).toLinearEquiv.injective
  apply SingularDegreeZero.eval_injective
  exact (hL W hW).trans (hM W hW).symm

theorem Normalized.pathStable (hL : Normalized p δ n L) : PathStable p δ n := by
  intro W hW x y hxy
  have he := SingularDegreeZero.eval_eq_of_joined
    ((SingularCochains.cohomologyZeroIso _).hom (L (fundamentalClass δ n W hW))) hxy
  rw [hL W hW] at he
  by_cases hx : x ∈ complexSupport p W <;> by_cases hy : y ∈ complexSupport p W <;>
    simp [hx, hy] at he ⊢

/-- The cocycle vanishes on the complement, so the actual relative
singular sequence gives the required supported class. -/
theorem Normalized.respectsSupports (hL : Normalized p δ n L) :
    RespectsSupports p δ n 0 L := by
  intro W hW
  let F := complexSupport p W
  let j : C(↥(Fᶜ), Scheme.ComplexPoints p) := ⟨Subtype.val, continuous_subtype_val⟩
  apply (SingularSupports.exists_forget_iff_pullback_eq_zero (TopCat.ofHom j)
    (AmbientCycleClass.isClosed_complexSupport p W).isOpen_compl.isOpenEmbedding_subtypeVal F
    Subtype.range_val 0 _).mpr
  apply (SingularCochains.cohomologyZeroIso ↥(Fᶜ)).toLinearEquiv.injective
  change (SingularCochains.cohomologyZeroIso _).hom _ =
    (SingularCochains.cohomologyZeroIso _).hom _
  rw [SingularDegreeZeroNaturality.cohomologyZeroIso_pullback, map_zero]
  apply SingularDegreeZero.eval_injective
  funext x
  rw [SingularDegreeZero.eval_pullback, hL W hW, Set.indicator_of_notMem (show
    j x ∉ complexSupport p W from x.property)]
  rfl

/-- On each open the induced map has the same normalization on its own
integral supports, even if the open is empty. -/
theorem Normalized.restrict {U : Scheme.{0}} (i : U ⟶ Y) [IsOpenImmersion i]
    (hL : Normalized p δ n L) :
    letI := openImmersion_isNoetherian i
    Normalized (i ≫ p) (δ.comapOpenImmersion i) n
      (OpenCycleClass.restrict p δ n 0 L i hL.respectsSupports) := by
  have := openImmersion_isNoetherian i
  intro W hW
  let j := (SchemeBetti.map (y := p) i rfl).hom
  have hs : j ⁻¹' complexSupport p (openClosureSubscheme i W) =
      complexSupport (i ≫ p) W := by
    ext x
    change (∃ t, (j x).hom.base t ∈ (openClosureSubscheme i W).val.support) ↔
      ∃ t, x.hom.base t ∈ W.val.support
    rw [← openClosureSubscheme_comap i W, Scheme.IdealSheafData.support_comap]
    rfl
  rw [restrict_fundamentalClass, show SchemeBetti.pullback (y := p) i rfl 0 =
      SingularCochains.cohomologyPullback (TopCat.ofHom j) 0 from rfl,
    SingularDegreeZeroNaturality.cohomologyZeroIso_pullback]
  funext x
  rw [SingularDegreeZero.eval_pullback, hL, ← hs]
  exact (Set.indicator_comp_right j).symm

/-- Two independently constructed normalized maps satisfy the restriction square. -/
theorem Normalized.natural {U : Scheme.{0}} (i : U ⟶ Y) [IsOpenImmersion i]
    (hL : Normalized p δ n L) :
    letI := openImmersion_isNoetherian i
    ∀ a : RationalChowGroup (δ.comapOpenImmersion i) n →ₗ[ℚ] SchemeBetti.Cohomology (i ≫ p) 0,
      Normalized (i ≫ p) (δ.comapOpenImmersion i) n a →
      ∀ z, a (rationalChowOpenRestriction δ i n z) =
        SchemeBetti.pullback (y := p) i rfl 0 (L z) := by
  have := openImmersion_isNoetherian i
  intro a ha z
  rw [ha.unique (hL.restrict i), restrict_apply]

variable (p δ n)

omit [AlgebraicGeometry.IsNoetherian Y] in
theorem isEmpty_principalRelationData (hb : ∀ y, δ y ≤ n) :
    IsEmpty (PrincipalRelationData δ n) := by
  refine ⟨fun d ↦ ?_⟩
  have h : supportDegree δ d.1.val ≤ n := hb _
  rw [d.1.property] at h
  omega

/-- The component indicators give the actual degree-zero Betti map.
The upper bound rules out every degree-one-higher relation carrier. -/
def cycleClass (hb : ∀ y, δ y ≤ n) (hs : PathStable p δ n) :
    RationalChowGroup δ n →ₗ[ℚ] SchemeBetti.Cohomology p 0 :=
  AmbientCycleClass.ofGenerators p δ n 0 (fun W hW ↦
    (SingularCochains.cohomologyZeroIso _).inv (indicatorCocycle p W (hs W hW)))
    (fun d ↦ ((isEmpty_principalRelationData δ n hb).false d).elim)

theorem normalized (hb : ∀ y, δ y ≤ n) (hs : PathStable p δ n) :
    Normalized p δ n (cycleClass p δ n hb hs) := by
  intro W hW
  rw [cycleClass, AmbientCycleClass.ofGenerators_fundamentalClass]
  rw [Iso.inv_hom_id_apply]
  rfl

theorem respectsSupports (hb : ∀ y, δ y ≤ n) (hs : PathStable p δ n) :
    RespectsSupports p δ n 0 (cycleClass p δ n hb hs) :=
  (normalized p δ n hb hs).respectsSupports

/-- This isolates the obstruction when top-dimensional components meet. -/
theorem exists_normalized_iff (hb : ∀ y, δ y ≤ n) :
    (∃! a : RationalChowGroup δ n →ₗ[ℚ] SchemeBetti.Cohomology p 0, Normalized p δ n a) ↔
      PathStable p δ n := by
  constructor
  · rintro ⟨a, ha, _⟩
    exact ha.pathStable
  · intro hs
    exact ⟨cycleClass p δ n hb hs, normalized p δ n hb hs,
      fun _ ha ↦ ha.unique (normalized p δ n hb hs)⟩

section Irreducible

variable [IrreducibleSpace Y]

omit [AlgebraicGeometry.IsNoetherian Y] in
/-- The generic degree bounds every point, even without reducedness. -/
theorem generic_bound (y : Y) : δ y ≤ δ (genericPoint Y) := by
  have hy : y ≤ genericPoint Y := Scheme.le_iff_specializes.mpr (genericPoint_specializes y)
  by_cases hg : genericPoint Y ≤ y
  · rw [((Scheme.le_iff_specializes.mp hg).antisymm (Scheme.le_iff_specializes.mp hy)).eq]
  · exact (δ.strictMono (lt_of_le_not_ge hy hg)).le

omit [AlgebraicGeometry.IsNoetherian Y] in
private theorem support_univ (W : IntegralClosedSubscheme Y)
    (hW : supportDegree δ W = δ (genericPoint Y)) : (W.val.support : Set Y) = Set.univ := by
  have he : ambientGenericPoint W = genericPoint Y := by
    have hy : ambientGenericPoint W ≤ genericPoint Y :=
      Scheme.le_iff_specializes.mpr (genericPoint_specializes _)
    by_cases hg : genericPoint Y ≤ ambientGenericPoint W
    · exact ((Scheme.le_iff_specializes.mp hg).antisymm (Scheme.le_iff_specializes.mp hy)).eq
    · exact ((δ.strictMono (lt_of_le_not_ge hy hg)).ne hW).elim
  rw [← (ambientGenericPoint_isGenericPoint W).def, he, (genericPoint_spec Y).def]

omit [AlgebraicGeometry.IsNoetherian Y] in
theorem pathStable_generic : PathStable p δ (δ (genericPoint Y)) := by
  apply pathStable_of_open
  intro W hW
  rw [support_univ δ W hW]
  exact isOpen_univ

/-- The normalized map in generic degree needs no geometric input beyond
irreducibility, Noetherianity and the dimension function. -/
def genericCycleClass : RationalChowGroup δ (δ (genericPoint Y)) →ₗ[ℚ]
    SchemeBetti.Cohomology p 0 :=
  cycleClass p δ _ (generic_bound δ) (pathStable_generic p δ)

theorem genericCycleClass_respectsSupports :
    RespectsSupports p δ (δ (genericPoint Y)) 0 (genericCycleClass p δ) :=
  respectsSupports p δ _ (generic_bound δ) (pathStable_generic p δ)

/-- The reduced ambient generator maps to the actual constant one class. -/
theorem genericCycleClass_fundamentalClass (W : IntegralClosedSubscheme Y)
    (hW : supportDegree δ W = δ (genericPoint Y)) :
    genericCycleClass p δ (fundamentalClass δ _ W hW) =
      SingularDegreeZeroNaturality.constantClass (Scheme.ComplexPoints p) 1 := by
  have he : complexSupport p W = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨t⟩ : Nonempty (Spec (.of ℂ)) := inferInstance
    refine ⟨t, ?_⟩
    change x.hom.base t ∈ (W.val.support : Set Y)
    rw [support_univ δ W hW]
    trivial
  apply (SingularCochains.cohomologyZeroIso _).toLinearEquiv.injective
  apply SingularDegreeZero.eval_injective
  change SingularDegreeZero.eval _ ((SingularCochains.cohomologyZeroIso _).hom
      (cycleClass p δ _ _ _ _)) =
    SingularDegreeZero.eval _ ((SingularCochains.cohomologyZeroIso _).hom _)
  rw [normalized p δ _ _ _ W hW, he, Set.indicator_univ,
    SingularDegreeZeroNaturality.constantClass]
  rw [Iso.inv_hom_id_apply]
  rfl

/-- One complex point suffices to recover every generic-degree Chow class. -/
theorem genericCycleClass_injective [Nonempty (Scheme.ComplexPoints p)] :
    Function.Injective (genericCycleClass p δ) := by
  obtain ⟨x⟩ : Nonempty (Scheme.ComplexPoints p) := inferInstance
  let W := pointSupport Y (genericPoint Y)
  have hW : supportDegree δ W = δ (genericPoint Y) := by simp [W, supportDegree]
  let z := fundamentalClass δ _ W hW
  let e := (SingularDegreeZero.evalAt _ x).toLinearMap.comp
    (SingularCochains.cohomologyZeroIso _).hom.hom
  have hid : (e.smulRight z).comp (genericCycleClass p δ) = LinearMap.id := by
    apply OpenCycleClass.ext
    intro D hD
    have hg : ambientGenericPoint D = genericPoint Y :=
      (ambientGenericPoint_isGenericPoint D).eq (by
        rw [support_univ δ D hD]
        exact genericPoint_spec Y)
    have he : D = W := by
      unfold W
      rw [← hg, pointSupport_ambientGenericPoint]
    subst D
    rw [LinearMap.comp_apply, genericCycleClass_fundamentalClass, LinearMap.smulRight_apply]
    change SingularDegreeZero.evalAt _ x ((SingularCochains.cohomologyZeroIso _).hom
      (SingularDegreeZeroNaturality.constantClass _ 1)) • z = z
    rw [SingularDegreeZeroNaturality.constantClass, Iso.inv_hom_id_apply,
      SingularDegreeZero.evalAt_apply, SingularDegreeZero.eval_constantClass, one_smul]
  have hleft : Function.LeftInverse (e.smulRight z) (genericCycleClass p δ) :=
    fun c ↦ LinearMap.congr_fun hid c
  exact hleft.injective

/-- For path-connected complex points this gives a full identification
of the top rational Chow group with rational Betti cohomology in degree zero. -/
theorem genericCycleClass_bijective [PathConnectedSpace (Scheme.ComplexPoints p)] :
    Function.Bijective (genericCycleClass p δ) := by
  refine ⟨genericCycleClass_injective p δ, ?_⟩
  intro b
  obtain ⟨x⟩ : Nonempty (Scheme.ComplexPoints p) := inferInstance
  let W := pointSupport Y (genericPoint Y)
  have hW : supportDegree δ W = δ (genericPoint Y) := by simp [W, supportDegree]
  let h := (SingularCochains.cohomologyZeroIso _).hom b
  let q := SingularDegreeZero.eval _ h x
  refine ⟨q • fundamentalClass δ _ W hW, ?_⟩
  rw [map_smul, genericCycleClass_fundamentalClass]
  apply (SingularCochains.cohomologyZeroIso _).toLinearEquiv.injective
  change (SingularCochains.cohomologyZeroIso _).hom _ = h
  rw [map_smul, SingularDegreeZeroNaturality.constantClass, Iso.inv_hom_id_apply]
  have he : q • SingularDegreeZero.constantClass (Scheme.ComplexPoints p) 1 =
      SingularDegreeZero.constantClass (Scheme.ComplexPoints p) q := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [he]
  exact SingularDegreeZero.constantClass_eval _ x h

end Irreducible

end HodgeConjecture.TopDimensionalCycleClass

end
