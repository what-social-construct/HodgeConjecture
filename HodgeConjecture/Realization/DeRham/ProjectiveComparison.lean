module

public import HodgeConjecture.Realization.DeRham.AnalyticComparisonRankOne

/-!
# The comparison on smooth projective complex varieties

Two points in Proj lie in a common affine open. A finite affine cover
gives second countability from finite generation of the coordinate rings.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace HodgeConjecture.GeometricHodge

section Graded

variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (G : ℕ → σ) [GradedRing G]

private theorem positive_open (x : Proj G) :
    ∃ (n : ℕ) (a : A), 0 < n ∧ a ∈ G n ∧ x ∈ Proj.basicOpen G a := by
  by_contra! h
  apply x.not_irrelevant_le
  rw [HomogeneousIdeal.irrelevant_le]
  intro i hi a ha
  exact of_not_not (h i a hi ha)

/-- Equalize degrees, then add the two homogeneous functions if neither
of the two original principal opens contains both points. -/
theorem proj_common_affine (x y : Proj G) :
    ∃ U : (Proj G).Opens, IsAffineOpen U ∧ x ∈ U ∧ y ∈ U := by
  obtain ⟨n, a, hn, ha, hx⟩ := positive_open G x
  obtain ⟨m, b, hm, hb, hy⟩ := positive_open G y
  by_cases h : y ∈ Proj.basicOpen G a
  · exact ⟨_, Proj.isAffineOpen_basicOpen G a ha hn, hx, h⟩
  by_cases k : x ∈ Proj.basicOpen G b
  · exact ⟨_, Proj.isAffineOpen_basicOpen G b hb hm, k, hy⟩
  have ha' : a ^ m ∈ G (m * n) := SetLike.pow_mem_graded m ha
  have hb' : b ^ n ∈ G (m * n) := by rw [Nat.mul_comm]; exact SetLike.pow_mem_graded n hb
  refine ⟨_, Proj.isAffineOpen_basicOpen G _ (add_mem ha' hb') (Nat.mul_pos hm hn), ?_, ?_⟩
  · have h₁ : x ∈ Proj.basicOpen G (a ^ m) := by rwa [Proj.basicOpen_pow G a m hm]
    have h₂ : x ∉ Proj.basicOpen G (b ^ n) := by rwa [Proj.basicOpen_pow G b n hn]
    simp only [Proj.mem_basicOpen, not_not] at h₁ h₂ ⊢
    intro e
    apply h₁
    change a ^ m ∈ x.asHomogeneousIdeal.toIdeal
    simpa using sub_mem (show a ^ m + b ^ n ∈ x.asHomogeneousIdeal.toIdeal from e)
      (show b ^ n ∈ x.asHomogeneousIdeal.toIdeal from h₂)
  · have h₁ : y ∈ Proj.basicOpen G (b ^ n) := by rwa [Proj.basicOpen_pow G b n hn]
    have h₂ : y ∉ Proj.basicOpen G (a ^ m) := by rwa [Proj.basicOpen_pow G a m hm]
    simp only [Proj.mem_basicOpen, not_not] at h₁ h₂ ⊢
    intro e
    apply h₁
    change b ^ n ∈ y.asHomogeneousIdeal.toIdeal
    simpa using sub_mem (show a ^ m + b ^ n ∈ y.asHomogeneousIdeal.toIdeal from e)
      (show a ^ m ∈ y.asHomogeneousIdeal.toIdeal from h₂)

end Graded

open Scheme.ComplexPoints

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Any two complex points of a projective scheme share an affine neighbourhood.
The full space of regular-function coordinates separates them there. -/
theorem t2Space_of_projective {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)}
    (hf : Projective f) : T2Space (Scheme.ComplexPoints f) := by
  obtain ⟨N, i, hi, _⟩ := hf
  obtain ⟨pt⟩ : Nonempty (Spec (.of ℂ)) := inferInstance
  constructor
  intro x y hxy
  obtain ⟨U, hU, hx, hy⟩ := proj_common_affine
    (MvPolynomial.homogeneousSubmodule (Fin (N+1)) ℂ) (i (x.hom.base pt)) (i (y.hom.base pt))
  let V := i ⁻¹ᵁ U
  let A := {z : Scheme.ComplexPoints f | z.Mem V}
  have hA : IsOpen A := isOpen_setOf_mem V
  have : T2Space A := (isClosedEmbedding_evalMap (y := f) (hU.preimage i)).isEmbedding.t2Space
  let a : A := ⟨x, (mem_iff pt).mpr hx⟩
  let b : A := ⟨y, (mem_iff pt).mpr hy⟩
  obtain ⟨S, T, hS, hT, ha, hb, hd⟩ := t2_separation (show a ≠ b from
    fun he ↦ hxy (congrArg Subtype.val he))
  exact ⟨_, _, hA.isOpenMap_subtype_val _ hS, hA.isOpenMap_subtype_val _ hT,
    ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, Set.disjoint_image_of_injective Subtype.val_injective hd⟩

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType f]

private theorem affine_second_countable {U : X.Opens} (hU : IsAffineOpen U) :
    SecondCountableTopology {p : Scheme.ComplexPoints f // p.Mem U} := by
  let := (constHom (y := f) U).toAlgebra
  have h : Algebra.FiniteType ℂ Γ(X, U) :=
    (f.finiteType_appLE (isAffineOpen_top _) hU (by simp)).comp
      (RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.symm.surjective)
  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp h
  let s : Fin n → Γ(X, U) := fun j ↦ g (MvPolynomial.X j)
  have hs : presentationHom f s = g.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun j ↦ ?_)
    · rw [presentationHom, MvPolynomial.eval₂Hom_C]
      exact (g.commutes c).symm
    · rw [presentationHom, MvPolynomial.eval₂Hom_X']
      rfl
  have surj : Function.Surjective (presentationHom f s) := by rw [hs]; exact hg
  exact (isClosedEmbedding_coords hU surj).isEmbedding.secondCountableTopology

/-- Finite affine charts give a countable basis for the analytic topology. -/
theorem second_countable [CompactSpace X] :
    SecondCountableTopology (Scheme.ComplexPoints f) := by
  obtain ⟨Us, hUs, hfin, hcover⟩ := X.isBasis_affineOpens.exists_finite_of_isCompact
    (U := ⊤) isCompact_univ
  let V (i : Us) := {p : Scheme.ComplexPoints f | p.Mem i.1}
  have : Finite Us := hfin.to_subtype
  have (i : Us) : SecondCountableTopology (V i) := affine_second_countable f (hUs i.2)
  apply secondCountableTopology_of_countable_cover (U := V) (fun i ↦ isOpen_setOf_mem i.1)
  apply Set.eq_univ_of_forall
  intro p
  obtain ⟨pt⟩ : Nonempty (Spec (.of ℂ)) := inferInstance
  have h : p.hom.base pt ∈ sSup Us := hcover ▸ (show p.hom.base pt ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨U, hU, hp⟩ := Opens.mem_sSup.mp h
  exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, (mem_iff pt).mpr hp⟩

namespace Variety

variable (V : Variety)

instance t2Space : T2Space (Scheme.ComplexPoints V.map) :=
  t2Space_of_projective V.projective

instance secondCountable : SecondCountableTopology (Scheme.ComplexPoints V.map) :=
  second_countable V.map

/-- The original comparison is faithful on the whole tensor space,
without a supplied topological condition or Betti number bound. -/
theorem comparison_injective (n : ℕ) :
    Function.Injective (holomorphicBettiComparison (x := V.map) V.dim n) :=
  holomorphicBettiComparison_injective V.dim n

/-- Finite rational Betti dimension suffices for invertibility on the
projective variety, with the topology discharged by the affine charts. -/
theorem comparison_bijective (n : ℕ)
    [FiniteDimensional ℚ (SchemeBetti.Cohomology V.map n)] :
    Function.Bijective (holomorphicBettiComparison (x := V.map) V.dim n) :=
  holomorphicBettiComparison_bijective V.dim n

/-- A path-connected point space gives invertibility in degree zero directly. -/
theorem comparison_zero_bijective [PathConnectedSpace (Scheme.ComplexPoints V.map)] :
    Function.Bijective (holomorphicBettiComparison (x := V.map) V.dim 0) :=
  holomorphicBettiComparison_zero_bijective V.dim

end Variety

end HodgeConjecture.GeometricHodge
