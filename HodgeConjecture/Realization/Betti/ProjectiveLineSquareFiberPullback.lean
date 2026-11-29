module

public import HodgeConjecture.Realization.Betti.ProjectiveLineAffinePointTransport
public import HodgeConjecture.Realization.Betti.Examples.ProjectiveLineSquareFiber
public import HodgeConjecture.Realization.Betti.ProjectiveLineFiniteSupportGysin
public import HodgeConjecture.Realization.Betti.ProjectiveLineSquareRamification

@[expose] public section

/-!
# Original supported square pullback and its regular two-point weights

The map is original relative precomposition on the actual finite fiber.
Its deck invariance is a genuine equation of original supported maps.
Actual affine transport of singleton Thom units then permutes the local
summands. The independently proved total degree fixes the common regular
weight only after this supported symmetry has been established.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.ProjectiveLineSquareFiberPullback

open CategoryTheory
open ProjectiveLineComplexPoints ProjectiveLineSquareFiber
open scoped BigOperators

local instance : DecidableEq Point := Classical.decEq Point

abbrev Fiber (p : Point) := SingularFiniteSupport.Support (fiber p)
abbrev SupportedFiber (p : Point) (n : ℕ) :=
  SingularSupports.Supported Point (fiber p : Set Point) n
abbrev unitThom := ProjectiveLineAffinePointTransport.unitThom

theorem fiberCondition (p : Point) : pointMap ⁻¹' ({p} : Set Point) ⊆ (fiber p : Set Point) :=
  (fiber_preimage p).symm.subset

def fiberPull (p : Point) (n : ℕ) :
    SingularSupports.Supported Point ({p} : Set Point) n →ₗ[ℚ] SupportedFiber p n :=
  SingularSupportsPullback.pullback pointMap
    (F := (fiber p : Set Point)) (G := ({p} : Set Point)) (fiberCondition p) n

theorem fiberPull_forget (p : Point) (n : ℕ) :
    (SingularSupports.forget Point (fiber p : Set Point) n).comp (fiberPull p n) =
      (SingularCochains.cohomologyPullback pointMap n).hom.comp
        (SingularSupports.forget Point ({p} : Set Point) n) :=
  SingularSupportsPullback.pullback_forget pointMap (fiberCondition p) n

def pulledThom (p : Point) : SupportedFiber p 2 := fiberPull p 2 (unitThom p)

theorem deckCondition (p : Point) : deckMap ⁻¹' (fiber p : Set Point) ⊆ (fiber p : Set Point) :=
  (deck_preimage_fiber p).subset

def deckPull (p : Point) (n : ℕ) : SupportedFiber p n →ₗ[ℚ] SupportedFiber p n :=
  SingularSupportsPullback.pullback deckMap
    (F := (fiber p : Set Point)) (G := (fiber p : Set Point)) (deckCondition p) n

theorem pulledThom_deck_invariant (p : Point) :
    deckPull p 2 (pulledThom p) = pulledThom p :=
  SingularSupportsPullback.pullback_deck_invariant_apply pointMap deckMap
    (fiberCondition p) (deckCondition p) deck_square 2 (unitThom p)

theorem deckPermutation_involutive (p : Point) : Function.Involutive (deckPermutation p) := by
  intro q
  apply Subtype.ext
  exact deck_involutive q.val

theorem deckPermutation_eq_iff (p : Point) (q r : Fiber p) :
    q = deckPermutation p r ↔ deckPermutation p q = r := by
  constructor
  · intro h
    rw [h]
    exact deckPermutation_involutive p r
  · intro h
    have h' := congrArg (deckPermutation p) h
    rw [deckPermutation_involutive] at h'
    exact h'

def deckH0Pull (p : Point) : SingularFiniteSupport.H0 (fiber p) →ₗ[ℚ]
    SingularFiniteSupport.H0 (fiber p) :=
  (SingularCochains.cohomologyPullback (TopCat.ofHom (deckFiberMap p)) 0).hom

theorem deckCoordinates (p : Point) (z : SingularFiniteSupport.H0 (fiber p)) (q : Fiber p) :
    SingularFiniteSupport.coordinates (fiber p) (deckH0Pull p z) q =
      SingularFiniteSupport.coordinates (fiber p) z (deckPermutation p q) :=
  SingularFiniteSupport.discreteCoordinates_pullback (deckFiberMap p) z q

theorem deckH0Pull_delta (p : Point) (r : Fiber p) :
    deckH0Pull p (SingularFiniteSupport.deltaClass (fiber p) r) =
      SingularFiniteSupport.deltaClass (fiber p) (deckPermutation p r) := by
  classical
  apply (SingularFiniteSupport.coordinates (fiber p)).injective
  funext q
  rw [deckCoordinates, SingularFiniteSupport.coordinates_deltaClass,
    SingularFiniteSupport.coordinates_deltaClass]
  by_cases h : r = deckPermutation p q
  · rw [ite_eq_left h, ite_eq_left ((deckPermutation_eq_iff p r q).mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun he ↦ h ((deckPermutation_eq_iff p r q).mpr he))]

theorem deckSingletonImage (p : Point) (q : Fiber p) :
    ProjectiveLineAffine.affineMap 0 negativeUnit (deckPermutation p q).val = q.val :=
  deck_involutive q.val

theorem deckSingletonCondition (p : Point) (q : Fiber p) :
    deckMap ⁻¹' ({q.val} : Set Point) ⊆ ({(deckPermutation p q).val} : Set Point) :=
  ProjectiveLineAffinePointTransport.singletonCondition 0 negativeUnit
    (deckPermutation p q).val q.val (deckSingletonImage p q)

/-- Actual singleton pullback and extension naturality permute the original Thom summands. -/
theorem deck_singletonExtension_unit (p : Point) (q : Fiber p) :
    deckPull p 2 (SingularSupports.singletonExtension Point (fiber p) q 2 (unitThom q.val)) =
      SingularSupports.singletonExtension Point (fiber p) (deckPermutation p q) 2
        (unitThom (deckPermutation p q).val) := by
  have h := SingularSupportsPullback.pullback_singletonExtension deckMap (fiber p)
    (fiber p : Set Point) (deckCondition p) q ({(deckPermutation p q).val} : Set Point)
    (deckSingletonCondition p q)
    (Set.singleton_subset_iff.mpr (deckPermutation p q).property) 2 (unitThom q.val)
  change deckPull p 2 (SingularSupports.singletonExtension Point (fiber p) q 2 (unitThom q.val)) =
    SingularSupports.extension Point
      (Set.singleton_subset_iff.mpr (deckPermutation p q).property) 2
      (ProjectiveLineAffinePointTransport.singletonPullOfImage 0 negativeUnit
        (deckPermutation p q).val q.val (deckSingletonImage p q) 2 (unitThom q.val)) at h
  rw [ProjectiveLineAffinePointTransport.singletonPullOfImage_unit] at h
  exact h

theorem deck_delta_supported (p : Point) (q : Fiber p) :
    deckPull p 2 (ProjectiveLineFiniteSupportGysin.supportedGysin (fiber p)
      (SingularFiniteSupport.deltaClass (fiber p) q)) =
    ProjectiveLineFiniteSupportGysin.supportedGysin (fiber p)
      (SingularFiniteSupport.deltaClass (fiber p) (deckPermutation p q)) := by
  rw [ProjectiveLineFiniteSupportGysin.supportedGysin_deltaClass,
    ProjectiveLineFiniteSupportGysin.supportedGysin_deltaClass]
  exact deck_singletonExtension_unit p q

theorem deck_supportedGysin (p : Point) (z : SingularFiniteSupport.H0 (fiber p)) :
    deckPull p 2 (ProjectiveLineFiniteSupportGysin.supportedGysin (fiber p) z) =
      ProjectiveLineFiniteSupportGysin.supportedGysin (fiber p) (deckH0Pull p z) := by
  let L := (deckPull p 2).comp (ProjectiveLineFiniteSupportGysin.supportedGysin (fiber p))
  let R := (ProjectiveLineFiniteSupportGysin.supportedGysin (fiber p)).comp (deckH0Pull p)
  have hdelta (q : Fiber p) :
      L (SingularFiniteSupport.deltaClass (fiber p) q) =
        R (SingularFiniteSupport.deltaClass (fiber p) q) := by
    change deckPull p 2 (ProjectiveLineFiniteSupportGysin.supportedGysin (fiber p)
      (SingularFiniteSupport.deltaClass (fiber p) q)) =
      ProjectiveLineFiniteSupportGysin.supportedGysin (fiber p)
        (deckH0Pull p (SingularFiniteSupport.deltaClass (fiber p) q))
    rw [deckH0Pull_delta]
    exact deck_delta_supported p q
  have heq : L = R := by
    apply LinearMap.ext
    intro v
    rw [← SingularFiniteSupport.sum_coordinates_deltaClass (fiber p) v, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [map_smul, map_smul, hdelta]
  exact LinearMap.congr_fun heq z

/-- The coefficients are read from the independently proved original supported decomposition. -/
def coefficients (p : Point) : SupportedFiber p 2 →ₗ[ℚ] SingularFiniteSupport.H0 (fiber p) :=
  (ProjectiveLineFiniteSupportGysin.gysinEquiv (fiber p)).symm.toLinearMap

theorem gysin_coefficients (p : Point) (z : SupportedFiber p 2) :
    ProjectiveLineFiniteSupportGysin.supportedGysin (fiber p) (coefficients p z) = z := by
  rw [← ProjectiveLineFiniteSupportGysin.gysinEquiv_apply]
  exact (ProjectiveLineFiniteSupportGysin.gysinEquiv (fiber p)).apply_symm_apply z

theorem coefficients_supportedGysin (p : Point)
    (z : SingularFiniteSupport.H0 (fiber p)) :
    coefficients p (ProjectiveLineFiniteSupportGysin.supportedGysin (fiber p) z) = z := by
  change (ProjectiveLineFiniteSupportGysin.gysinEquiv (fiber p)).symm
    (ProjectiveLineFiniteSupportGysin.supportedGysin (fiber p) z) = z
  rw [← ProjectiveLineFiniteSupportGysin.gysinEquiv_apply, LinearEquiv.symm_apply_apply]

def localWeights (p : Point) (z : SupportedFiber p 2) (q : Fiber p) : ℚ :=
  SingularFiniteSupport.coordinates (fiber p) (coefficients p z) q

theorem localWeights_supportedGysin (p : Point)
    (z : SingularFiniteSupport.H0 (fiber p)) (q : Fiber p) :
    localWeights p (ProjectiveLineFiniteSupportGysin.supportedGysin (fiber p) z) q =
      SingularFiniteSupport.coordinates (fiber p) z q := by
  unfold localWeights
  rw [coefficients_supportedGysin]

/-- Supported deck invariance forces actual local coefficients to be permuted equally. -/
theorem deck_invariant_weights (p : Point) (z : SupportedFiber p 2)
    (hz : deckPull p 2 z = z) (q : Fiber p) :
    localWeights p z (deckPermutation p q) = localWeights p z q := by
  have hv : deckH0Pull p (coefficients p z) = coefficients p z := by
    apply (ProjectiveLineFiniteSupportGysin.supportedGysin_bijective (fiber p)).injective
    calc
      _ = deckPull p 2 (ProjectiveLineFiniteSupportGysin.supportedGysin (fiber p)
          (coefficients p z)) := (deck_supportedGysin p (coefficients p z)).symm
      _ = deckPull p 2 z := congrArg (deckPull p 2) (gysin_coefficients p z)
      _ = z := hz
      _ = _ := (gysin_coefficients p z).symm
  have h := congrArg (fun v ↦ SingularFiniteSupport.coordinates (fiber p) v q) hv
  rw [deckCoordinates] at h
  exact h

def positiveRoot (a : ℂ) : Fiber (finite a) :=
  ⟨finite (Complex.sqrt a), by rw [fiber_finite]; exact Finset.mem_insert_self _ _⟩

def negativeRoot (a : ℂ) : Fiber (finite a) :=
  ⟨finite (-Complex.sqrt a), by rw [fiber_finite]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

theorem fiberPoint_cases (a : ℂ) (q : Fiber (finite a)) :
    q = positiveRoot a ∨ q = negativeRoot a := by
  have hm (x : Point) : x ∈ fiber (finite a) ↔
      x = finite (Complex.sqrt a) ∨ x = finite (-Complex.sqrt a) := by
    rw [fiber_finite, Finset.mem_insert, Finset.mem_singleton]
  have hq := (hm q.val).mp q.property
  exact hq.imp (fun h ↦ Subtype.ext h) (fun h ↦ Subtype.ext h)

theorem deck_positiveRoot (a : ℂ) :
    deckPermutation (finite a) (positiveRoot a) = negativeRoot a :=
  Subtype.ext (deck_positive_root a)

/-- Symmetry is established before any total-degree equation is used. -/
theorem unramified_weights_equal (a : ℂ) (z : SupportedFiber (finite a) 2)
    (hz : deckPull (finite a) 2 z = z) :
    localWeights (finite a) z (positiveRoot a) = localWeights (finite a) z (negativeRoot a) := by
  have h := deck_invariant_weights (finite a) z hz (positiveRoot a)
  rw [deck_positiveRoot] at h
  exact h.symm

/-- Total degree two concentrated at one regular root fails actual supported deck symmetry. -/
theorem concentrated_two_not_deck_invariant (a : ℂ) (ha : a ≠ 0) :
    deckPull (finite a) 2 (ProjectiveLineFiniteSupportGysin.supportedGysin (fiber (finite a))
      ((2 : ℚ) • SingularFiniteSupport.deltaClass (fiber (finite a)) (positiveRoot a))) ≠
    ProjectiveLineFiniteSupportGysin.supportedGysin (fiber (finite a))
      ((2 : ℚ) • SingularFiniteSupport.deltaClass (fiber (finite a)) (positiveRoot a)) := by
  classical
  intro hz
  have hroot : positiveRoot a ≠ negativeRoot a := by
    intro h
    exact roots_distinct ha (finite_injective (congrArg Subtype.val h))
  have h := unramified_weights_equal a _ hz
  simp only [localWeights_supportedGysin] at h
  simp only [map_smul, Pi.smul_apply, SingularFiniteSupport.coordinates_deltaClass] at h
  norm_num [hroot] at h

/-- The total native class fixes the common coefficient only after supported symmetry. -/
theorem regular_rigidity {a : ℂ} (ha : a ≠ 0) (z : SupportedFiber (finite a) 2)
    (hz : deckPull (finite a) 2 z = z)
    (habs : SingularSupports.forget Point (fiber (finite a) : Set Point) 2 z =
      (2 : ℚ) • ProjectiveLineBettiCohomology.coverGenerator) :
    z = ProjectiveLineFiniteSupportGysin.supportedGysin (fiber (finite a))
      (SingularDegreeZeroNaturality.constantClass (Fiber (finite a)) 1) := by
  let S := fiber (finite a)
  let v := coefficients (finite a) z
  let c := localWeights (finite a) z (positiveRoot a)
  have hconst : v = SingularDegreeZeroNaturality.constantClass (Fiber (finite a)) c := by
    apply (SingularFiniteSupport.coordinates S).injective
    funext q
    rw [SingularFiniteSupport.coordinates_constantClass]
    rcases fiberPoint_cases a q with rfl | rfl
    · rfl
    · exact (unramified_weights_equal a z hz).symm
  have hscale : ((2 : ℚ) * c) • ProjectiveLineBettiCohomology.coverGenerator =
      (2 : ℚ) • ProjectiveLineBettiCohomology.coverGenerator := by
    calc
      _ = ProjectiveLineFiniteSupportGysin.gysin S
          (SingularDegreeZeroNaturality.constantClass (Fiber (finite a)) c) := by
        rw [ProjectiveLineFiniteSupportGysin.gysin_apply,
          SingularFiniteSupport.sumCoordinates_constantClass]
        simp only [S, fiber_card_finite ha, Nat.cast_ofNat]
      _ = ProjectiveLineFiniteSupportGysin.gysin S v := congrArg _ hconst.symm
      _ = SingularSupports.forget Point (S : Set Point) 2 z := by
        change SingularSupports.forget Point (S : Set Point) 2
          (ProjectiveLineFiniteSupportGysin.supportedGysin S v) = _
        rw [gysin_coefficients]
      _ = _ := habs
  have hzero : (((2 : ℚ) * c) - 2) • ProjectiveLineBettiCohomology.coverGenerator = 0 := by
    rw [sub_smul, hscale, sub_self]
  have hc : (2 : ℚ) * c - 2 = 0 :=
    (smul_eq_zero.mp hzero).resolve_right ProjectiveLineBettiCohomology.coverGenerator_ne_zero
  have hc' : c = 1 := by linarith
  calc
    z = ProjectiveLineFiniteSupportGysin.supportedGysin S v := (gysin_coefficients (finite a) z).symm
    _ = _ := by rw [hconst, hc']

theorem pulledThom_forget (p : Point) :
    SingularSupports.forget Point (fiber p : Set Point) 2 (pulledThom p) =
      (2 : ℚ) • ProjectiveLineBettiCohomology.coverGenerator := by
  have h := LinearMap.congr_fun (fiberPull_forget p 2) (unitThom p)
  change SingularSupports.forget Point (fiber p : Set Point) 2 (pulledThom p) =
    SingularCochains.cohomologyPullback pointMap 2
      (SingularSupports.forget Point ({p} : Set Point) 2 (unitThom p)) at h
  rw [ProjectiveLineAffinePointTransport.unitThom_forget,
    ProjectiveLineSquareRamification.cohomologyPullback_square] at h
  exact h

theorem unramified_pullback_unit (a : ℂ) (ha : a ≠ 0) :
    pulledThom (finite a) = ProjectiveLineFiniteSupportGysin.supportedGysin (fiber (finite a))
      (SingularDegreeZeroNaturality.constantClass (Fiber (finite a)) 1) :=
  regular_rigidity ha _ (pulledThom_deck_invariant _) (pulledThom_forget _)

theorem unramified_coordinates (a : ℂ) (ha : a ≠ 0) (q : Fiber (finite a)) :
    localWeights (finite a) (pulledThom (finite a)) q = 1 := by
  rw [unramified_pullback_unit a ha]
  rw [localWeights_supportedGysin]
  exact SingularFiniteSupport.coordinates_constantClass _ _ _

end HodgeConjecture.ProjectiveLineSquareFiberPullback

end
