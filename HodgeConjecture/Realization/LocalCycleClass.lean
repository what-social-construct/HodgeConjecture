module

public import HodgeConjecture.Realization.CycleResidues
public import HodgeConjecture.Realization.CycleIntersections
public import HodgeConjecture.Realization.Betti.ComponentRestriction
public import HodgeConjecture.Realization.Betti.PuncturedNeighborhood

@[expose] public section

/-!
# Componentwise construction of an ambient cycle class

Classes on a generator away from an exceptional subset extend uniquely
under two lower-support vanishings. For a principal divisor, the locus
of pairwise intersections has strictly smaller degree. Under a single
vanishing, compare one complement class with the required multiplicity
on each separated component. This test is equivalent to descent.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.AmbientCycleClass

open AlgebraicGeometry CategoryTheory SchemeCycles OpenCycleClass SingularSupports

variable {Y : Scheme.{0}} (p : Y ⟶ Spec (.of ℂ)) (δ : DimensionFunction Y) (n : ℤ)

/-- The lower-support vanishing needed in a single Betti degree. -/
def LowerVanishing (m : ℕ) : Prop :=
  ∀ D : Set Y, IsClosed D → (∀ y ∈ D, δ y < n) →
    Subsingleton (Supported _ (pointsOver p D) m)

/-- In the bottom degree (in particular, zero for the structural grading)
there are no lower supports to check, in any cohomological degree. -/
theorem lowerVanishing_of_bound (hb : ∀ y, n ≤ δ y) (m : ℕ) :
    LowerVanishing p δ n m := by
  intro D _ hD
  have he : pointsOver p D = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨t, ht⟩
    exact (hb _).not_gt (hD _ ht)
  rw [he]
  exact ModuleCat.isZero_iff_subsingleton.mp (empty_isZero _ _)

section Extend

variable (m : ℕ) (hm : LowerVanishing p δ n m) (hs : LowerVanishing p δ n (m + 1))
  (W : IntegralClosedSubscheme Y) (D : Set Y)
  (hD : IsClosed D) (hlt : ∀ y ∈ D, δ y < n) (hsub : D ⊆ W.val.support)

theorem pointsOver_subset (h : D ⊆ W.val.support) : pointsOver p D ⊆ complexSupport p W :=
  fun _ ⟨t, ht⟩ ↦ ⟨t, h ht⟩

/-- Extend a supported orientation given on the complement of a lower-degree locus. -/
def extend (τ : Supported _ (remaining _ (complexSupport p W) (pointsOver p D)) m) :
    Supported _ (complexSupport p W) m :=
  (removalEquiv _ _ _ (pointsOver_subset p W D hsub) m
    (hm D hD hlt) (hs D hD hlt)).symm τ

theorem extend_eq_iff (τ : Supported _ (remaining _ (complexSupport p W) (pointsOver p D)) m)
    (z : Supported _ (complexSupport p W) m) :
    extend p δ n m hm hs W D hD hlt hsub τ = z ↔
      τ = remove _ (complexSupport p W) (pointsOver p D) m z :=
  (removalEquiv _ _ _ (pointsOver_subset p W D hsub) m
    (hm D hD hlt) (hs D hD hlt)).symm_apply_eq

end Extend

/-- One source of such an orientation, from a punctured neighborhood
on the remaining stratum. This only uses one neighborhood when given. -/
def fromPunctured (k : ℕ) (hm : LowerVanishing p δ n (k + 1))
    (hs : LowerVanishing p δ n (k + 1 + 1)) (W : IntegralClosedSubscheme Y)
    (D : Set Y) (hD : IsClosed D) (hlt : ∀ y ∈ D, δ y < n) (hsub : D ⊆ W.val.support)
    (U : Set ↥((pointsOver p D)ᶜ)) (hU : IsOpen U)
    (hFU : remaining _ (complexSupport p W) (pointsOver p D) ⊆ U)
    (β : SingularCochains.Cohomology
      (TopCat.of ↥(U ∩ (remaining _ (complexSupport p W) (pointsOver p D))ᶜ)) k) :
    Supported _ (complexSupport p W) (k + 1) :=
  extend p δ n _ hm hs W D hD hlt hsub
    (puncturedBoundary _ _ U ((isClosed_complexSupport p W).preimage continuous_subtype_val)
      hU hFU k β)

section Components

variable (c : cyclesOfDegree ℚ δ n)

/-- Index only the nonzero coefficients of this representative. -/
abbrev Term := ↥(coefficients δ n c).support

abbrev carrier (i : Term δ n c) := complexSupport p i.val.val

def crossings : Set Y :=
  intersections (fun i : Term δ n c ↦ i.val.val)

theorem crossings_lt : ∀ y ∈ crossings δ n c, δ y < n :=
  intersections_lt δ n (fun i : Term δ n c ↦ i.val.val)
    (fun _ _ he ↦ Subtype.ext (Subtype.ext he)) (fun i ↦ i.val.property)

/-- Compare a proposed class separately with each generator, with its actual
coefficient. All other components have been removed in each equation. -/
def MatchesComponents (m : ℕ) (τ : Representatives p δ n m)
    (z : Supported _ (cycleSupport p δ n c) m) : Prop :=
  ∀ i : Term δ n c,
    piece _ (carrier p δ n c) (pointsOver p (crossings δ n c)) m i z =
      coefficients δ n c i.val •
        piece _ (carrier p δ n c) (pointsOver p (crossings δ n c)) m i
          (extension _ (Set.subset_iUnion (carrier p δ n c) i) m (τ i.val.val i.val.property))

theorem weightedClass_matches (m : ℕ) (τ : Representatives p δ n m) :
    MatchesComponents p δ n c m τ (weightedClass p δ n m τ c) := by
  classical
  intro i
  rw [weightedClass, map_sum, Finset.sum_eq_single i]
  · rw [map_smul]
  · intro j _ hne
    rw [map_smul]
    exact (congrArg (fun z ↦ coefficients δ n c j.val • z)
      (piece_extension_ne _ (carrier p δ n c) (pointsOver p (crossings δ n c)) m i j hne
        (τ j.val.val j.val.property))).trans (smul_zero _)
  · simp

theorem matchesComponents_iff (m : ℕ) (hm : LowerVanishing p δ n m)
    (τ : Representatives p δ n m) (z : Supported _ (cycleSupport p δ n c) m) :
    MatchesComponents p δ n c m τ z ↔ z = weightedClass p δ n m τ c := by
  constructor
  · intro h
    let W := fun i : Term δ n c ↦ i.val.val
    exact eq_of_piece_eq _ (carrier p δ n c) (pointsOver p (crossings δ n c))
      (fun i ↦ isClosed_complexSupport p (W i)) (pointsOver_intersections_subset p W)
      (disjoint_off_intersections p W) m
      (hm _ (isClosed_intersections W) (crossings_lt δ n c)) _ _
      (fun i ↦ (h i).trans (weightedClass_matches p δ n c m τ i).symm)
  · rintro rfl
    exact weightedClass_matches p δ n c m τ

end Components

variable [IsNoetherian Y] (k : ℕ) (τ : Representatives p δ n (k + 1))

/-- For each principal divisor one and the same complement class must supply
the prescribed residues on *all* its components. -/
def HasComponentResidues : Prop :=
  ∀ d : PrincipalRelationData δ n, ∃ b,
    MatchesComponents p δ n (divisor δ n d) (k + 1) τ
      (residue _ (cycleSupport p δ n (divisor δ n d)) k b)

theorem hasComponentResidues_iff (hm : LowerVanishing p δ n (k + 1)) :
    HasComponentResidues p δ n k τ ↔ HasResidues p δ n k τ :=
  forall_congr' fun d ↦ exists_congr fun _ ↦
    matchesComponents_iff p δ n (divisor δ n d) _ hm τ _

/-- No linear map on Chow groups or global principal-divisor identity is an input. -/
def ofComponentResidues (hm : LowerVanishing p δ n (k + 1))
    (h : HasComponentResidues p δ n k τ) :
    RationalChowGroup δ n →ₗ[ℚ] SchemeBetti.Cohomology p (k + 1) :=
  ofResidues p δ n k τ ((hasComponentResidues_iff p δ n k τ hm).mp h)

theorem ofComponentResidues_respectsSupports (hm : LowerVanishing p δ n (k + 1))
    (h : HasComponentResidues p δ n k τ) :
    RespectsSupports p δ n (k + 1) (ofComponentResidues p δ n k τ hm h) :=
  ofResidues_respectsSupports p δ n k τ _

/-- On an arbitrary open, the value on an integral generator is the
pullback of the absolute orientation of its reduced closure. -/
theorem ofComponentResidues_restrict (hm : LowerVanishing p δ n (k + 1))
    (h : HasComponentResidues p δ n k τ) {U : Scheme.{0}} (i : U ⟶ Y) [IsOpenImmersion i]
    (W : IntegralClosedSubscheme U) (hW : supportDegree (δ.comapOpenImmersion i) W = n) :
    letI := openImmersion_isNoetherian i
    OpenCycleClass.restrict p δ n (k + 1) (ofComponentResidues p δ n k τ hm h) i
        (ofComponentResidues_respectsSupports p δ n k τ hm h)
        (fundamentalClass (δ.comapOpenImmersion i) n W hW) =
      SchemeBetti.pullback (y := p) i rfl (k + 1)
        (absolute p δ n (k + 1) τ (openClosureSubscheme i W)
          ((supportDegree_openClosureSubscheme δ i W).trans hW)) := by
  have := openImmersion_isNoetherian i
  rw [restrict_fundamentalClass, ofComponentResidues, ofResidues_fundamentalClass]

end HodgeConjecture.AmbientCycleClass

end
