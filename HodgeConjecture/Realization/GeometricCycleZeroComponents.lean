module

public import HodgeConjecture.Realization.GeometricCycleZero
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Components in an étale chart

Over a factorial domain, two generalizations of a point in an étale
chart have a common generalization. In a standard étale presentation,
invertibility of the derivative forces exactly one prime factor of the
defining polynomial through the point. Its generic point suffices.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GeometricHodge

open Polynomial

private theorem prime_factor_mem {A : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] (I : Ideal A) [I.IsPrime] (a : A)
    (ha : a ≠ 0) (hI : a ∈ I) : ∃ p, Prime p ∧ p ∈ I ∧ p ∣ a := by
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (ha rfl).elim
  | h₂ a hu => exact (Ideal.notMem_of_isUnit _ hu hI).elim
  | h₃ a p h hp ih =>
    rcases ‹I.IsPrime›.mem_or_mem hI with hpI | haI
    · exact ⟨p, hp, hpI, dvd_mul_right p a⟩
    · obtain ⟨q, hq, hqI, hqa⟩ := ih h haI
      exact ⟨q, hq, hqI, hqa.trans (dvd_mul_left a p)⟩

variable {R S : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing S] [Algebra R S]

private theorem standardEtale_prime (P : StandardEtalePresentation R S)
    (I : Ideal S) [I.IsPrime] :
    ∃ L : Ideal S, L.IsPrime ∧ ∀ J : Ideal S, J.IsPrime → J ≤ I → L ≤ J := by
  let φ : R[X] →+* S := (aeval P.x).toRingHom
  have hf : P.f ∈ Ideal.comap φ I := by
    change aeval P.x P.f ∈ I
    rw [P.hasMap.1]
    exact I.zero_mem
  obtain ⟨u, hu, huI, v, huv⟩ := prime_factor_mem _ P.f P.monic_f.ne_zero hf
  change aeval P.x u ∈ I at huI
  have hvI : aeval P.x v ∉ I := by
    intro hv
    apply Ideal.notMem_of_isUnit I P.hasMap.isUnit_derivative_f
    rw [huv, derivative_mul, map_add, map_mul, map_mul]
    exact I.add_mem (I.mul_mem_left _ hv) (I.mul_mem_right _ huI)
  let K : Ideal R[X] := Ideal.span {u}
  have : K.IsPrime := (Ideal.span_singleton_prime hu.ne_zero).mpr hu
  have hKI : K ≤ Ideal.comap φ I := (Ideal.span_singleton_le_iff_mem _).mpr huI
  let ψ : R[X] →ₐ[R] K.ResidueField := IsScalarTower.toAlgHom R _ _
  let x := ψ X
  have hx (q : R[X]) : aeval x q = 0 ↔ q ∈ K := by
    rw [show aeval x = ψ from by ext; simp [x]]
    exact Ideal.algebraMap_residueField_eq_zero
  have hm : P.P.HasMap x := by
    refine ⟨(hx _).mpr (Ideal.mem_span_singleton.mpr ⟨v, huv⟩), isUnit_iff_ne_zero.mpr ?_⟩
    exact fun h ↦ Ideal.notMem_of_isUnit I P.hasMap.2 (hKI ((hx _).mp h))
  let e := (P.P.lift x hm).comp P.equivRing.toAlgHom
  have he : e P.x = x := by simp [e]
  refine ⟨RingHom.ker e, RingHom.ker_isPrime e, ?_⟩
  intro J hJ hJI b hb
  have huJ : aeval P.x u ∈ J := by
    have hz := P.hasMap.1
    rw [huv, map_mul] at hz
    exact (hJ.mem_or_mem_of_mul_eq_zero hz).resolve_right (fun h ↦ hvI (hJI h))
  have hKJ : K ≤ Ideal.comap φ J := (Ideal.span_singleton_le_iff_mem _).mpr huJ
  obtain ⟨q, n, hq⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x b
  have hqK : q ∈ K := by
    apply (hx _).mp
    rw [← he, aeval_algHom_apply, ← hq, map_mul, RingHom.mem_ker.mp hb, zero_mul]
  have hqJ : aeval P.x q ∈ J := hKJ hqK
  rw [← hq] at hqJ
  exact (hJ.mem_or_mem hqJ).resolve_right (Ideal.notMem_of_isUnit J (P.hasMap.2.pow n))

/-- The primes under a given prime in an étale algebra over a UFD have a least member. -/
theorem etale_least_prime (R : Type*) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {A : Type*} [CommRing A] [Algebra R A] [Algebra.Etale R A] (I : Ideal A) [I.IsPrime] :
    ∃ L : Ideal A, L.IsPrime ∧ ∀ J : Ideal A, J.IsPrime → J ≤ I → L ≤ J := by
  obtain ⟨u, hu, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) I
  let B := Localization.Away u
  let g := algebraMap A B
  have hd : Disjoint (Submonoid.powers u : Set A) (I : Set A) :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime _).mpr hu
  have : (I.map g).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint
    (Submonoid.powers u) B I inferInstance hd
  obtain ⟨P⟩ : Nonempty (StandardEtalePresentation R B) := inferInstance
  obtain ⟨L, hL, hmin⟩ := standardEtale_prime P (I.map g)
  refine ⟨L.under A, inferInstance, ?_⟩
  intro J hJ hJI
  have hdJ := hd.mono_right (show (J : Set A) ⊆ I from hJI)
  have hJ' := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers u) B J hJ hdJ
  have h := hmin _ hJ' (Ideal.map_mono hJI)
  exact (Ideal.comap_mono (f := g) h).trans_eq
    (IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers u) B hJ hdJ)

open AlgebraicGeometry CategoryTheory SchemeCycles TopDimensionalCycleClass TopologicalSpace

private theorem etale_dominator {A B : CommRingCat.{0}} [IsDomain A]
    [UniqueFactorizationMonoid A] (g : Spec B ⟶ Spec A) [Etale g] (x : Spec B) :
    ∃ a : Spec B, ∀ y : Spec B, y ⤳ x → a ⤳ y := by
  let φ := Spec.preimage g
  let _ := φ.hom.toAlgebra
  have : Algebra.Etale A B := by
    rw [← RingHom.etale_algebraMap, RingHom.algebraMap_toAlgebra]
    apply (HasRingHomProperty.Spec_iff (P := @Etale)).mp
    unfold φ
    rw [Spec.map_preimage]
    infer_instance
  obtain ⟨L, hL, hmin⟩ := etale_least_prime A (x : PrimeSpectrum B).asIdeal
  refine ⟨(⟨L, hL⟩ : PrimeSpectrum B), ?_⟩
  intro y hy
  exact (PrimeSpectrum.le_iff_specializes _ _).mp
    (hmin (y : PrimeSpectrum B).asIdeal inferInstance
      ((PrimeSpectrum.le_iff_specializes _ _).mpr hy))

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType f]
  (d : ℕ) [SmoothOfRelativeDimension d f]

include f d in
/-- All generalizations of a scheme point lie under a single generic point. -/
theorem smooth_dominator (x : X) :
    ∃ a : X, ∀ y : X, y ⤳ x → a ⤳ y := by
  obtain ⟨V, hV, g, hx, hg, _⟩ := exists_etaleChart f d x
  have hmem : x ∈ Set.range hV.fromSpec := hV.range_fromSpec.symm ▸ hx
  obtain ⟨b, rfl⟩ := hmem
  obtain ⟨a, ha⟩ := etale_dominator g b
  refine ⟨hV.fromSpec a, ?_⟩
  intro y hy
  obtain ⟨c, hc, rfl⟩ := hV.fromSpec.isOpenEmbedding.generalizingMap hy
  exact (ha c hc).map hV.fromSpec.continuous

variable [IsNoetherian X]

/-- A top-dimensional support is clopen, including on disconnected schemes. -/
theorem isOpen_top_support (W : IntegralClosedSubscheme X)
    (hW : supportDegree (DimensionFunction.ofLocallyOfFiniteType ℂ X f) W = d) :
    IsOpen (W.val.support : Set X) := by
  let C : Set X := W.val.support
  have hη : IsGenericPoint (ambientGenericPoint W) C := ambientGenericPoint_isGenericPoint W
  have hstable {x y : X} (hx : x ∈ C) (hy : y ⤳ x) : y ∈ C := by
    obtain ⟨a, ha⟩ := smooth_dominator f d x
    have h := ha _ (hη.specializes hx)
    have he : a = ambientGenericPoint W := by
      by_cases h' : ambientGenericPoint W ⤳ a
      · exact (h.antisymm h').eq
      · have hlt := (DimensionFunction.ofLocallyOfFiniteType ℂ X f).strictMono
          (lt_of_le_not_ge (Scheme.le_iff_specializes.mpr h)
            (fun hle ↦ h' (Scheme.le_iff_specializes.mp hle)))
        rw [show DimensionFunction.ofLocallyOfFiniteType ℂ X f (ambientGenericPoint W) = d
          from hW] at hlt
        exact (hlt.not_ge (degree_le_smooth f d a)).elim
    rw [← hη.def, ← he]
    exact (ha y hy).mem_closure
  have he : Cᶜ = ⋃ a ∈ genericPoints X \ C, closure {a} := by
    ext x
    constructor
    · intro hx
      let T : irreducibleComponents X :=
        ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents _⟩
      let a := genericPoints.ofComponent T
      have ha : (a : X) ⤳ x :=
        (genericPoints.isGenericPoint_ofComponent T).specializes mem_irreducibleComponent
      refine Set.mem_iUnion₂.mpr ⟨a, ⟨a.property, ?_⟩, ha.mem_closure⟩
      exact fun h ↦ hx (W.val.support.isClosed.stableUnderSpecialization ha h)
    · intro hx h
      obtain ⟨a, ha, hax⟩ := Set.mem_iUnion₂.mp hx
      exact ha.2 (hstable h (specializes_iff_mem_closure.mpr hax))
  change IsOpen C
  rw [← isClosed_compl_iff, he]
  exact (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).sdiff.isClosed_biUnion
    (fun _ _ ↦ isClosed_closure)

/-- The normalized degree-zero Betti map, with no irreducibility or
path-connectedness requirement. -/
def componentCycleZero : Chow f d 0 →ₗ[ℚ] Betti f 0 :=
  cycleZeroOfPathStable f d (pathStable_of_open f _ d (isOpen_top_support f d))

theorem componentCycleZero_normalized :
    Normalized f (DimensionFunction.ofLocallyOfFiniteType ℂ X f) d (componentCycleZero f d) :=
  cycleZeroOfPathStable_normalized f d (pathStable_of_open f _ d (isOpen_top_support f d))

theorem componentCycleZero_respectsSupports :
    OpenCycleClass.RespectsSupports f (DimensionFunction.ofLocallyOfFiniteType ℂ X f) d 0
      (componentCycleZero f d) :=
  (componentCycleZero_normalized f d).respectsSupports

theorem componentCycleZero_eq [IrreducibleSpace X] :
    componentCycleZero f d = cycleZero f d :=
  (componentCycleZero_normalized f d).unique (cycleZero_normalized f d)

end HodgeConjecture.GeometricHodge
