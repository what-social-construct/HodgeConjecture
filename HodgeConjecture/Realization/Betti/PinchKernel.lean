module

public import HodgeConjecture.Realization.Betti.PinchDescent
public import HodgeConjecture.Realization.Betti.SingularContractible
public import HodgeConjecture.Realization.Betti.SpecializationCoverage

/-!
# The kernel of a collapse in rational singular homology

Suppose the image of i is closed and the inclusion of some open
neighborhood of the image factors through i up to homotopy. In positive
degree, the kernel of pushforward to the quotient collapsing the image
is exactly the image of pushforward along i. The quotient can be given
in any homeomorphic model. The argument works for an empty source,
without a finite-dimensionality hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.PinchDescent

open CategoryTheory SingularCochains SingularSubcomplexes SingularHomologyEvaluation

variable {X T Y : TopCat.{0}} (i : T ⟶ X) (q : X ⟶ Y) {n : ℕ}

/-- In positive degree, restriction along a constant map vanishes.
Factoring through its image also handles the empty source. -/
theorem restriction_zero_of_constant (f : T ⟶ Y) (hf : ∀ x y, f x = f y)
    (hn : n ≠ 0) (w : Cohomology Y n) : cohomologyPullback f n w = 0 := by
  let R := Set.range f
  let : TotallyDisconnectedSpace R := by
    refine ⟨fun _ _ _ x _ y _ ↦ Subtype.ext ?_⟩
    obtain ⟨a, ha⟩ := x.property
    obtain ⟨b, hb⟩ := y.property
    exact ha.symm.trans ((hf a b).trans hb)
  let a : T ⟶ TopCat.of R :=
    TopCat.ofHom ⟨fun x ↦ ⟨f x, x, rfl⟩, f.hom.continuous.subtype_mk _⟩
  let b := subsetInclusion Y R
  have h : cohomologyPullback b n w = 0 :=
    (ModuleCat.isZero_iff_subsingleton.mp
      (SingularContractible.isZero_cohomology_of_totallyDisconnected (TopCat.of R) n hn)).elim _ _
  change cohomologyPullback (a ≫ b) n w = 0
  rw [cohomologyPullback_comp, ModuleCat.comp_apply, h, map_zero]

variable (hc : IsClosed (Set.range i)) {U : Set X} (hU : IsOpen U)
    (hi : Set.range i ⊆ U) (r : TopCat.of U ⟶ T)
    (H : TopCat.Homotopy (subsetInclusion X U) (r ≫ i))
    (e : Pinch (Set.range i) ≃ₜ Y) (he : ∀ x, e (pinch (Set.range i) x) = q x)

include hc hU hi H he

/-- A class comes from the collapsed space exactly when its restriction
along the parametrization vanishes. -/
theorem descends_iff_restriction_zero (hn : n ≠ 0) (z : Cohomology X n) :
    (∃ w, cohomologyPullback q n w = z) ↔ cohomologyPullback i n z = 0 := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [← ModuleCat.comp_apply, ← cohomologyPullback_comp]
    apply restriction_zero_of_constant _ _ hn
    intro a b
    change q (i a) = q (i b)
    rw [← he, ← he]
    exact congrArg e ((pinch_eq_iff _ _ _).mpr (Or.inr ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩))
  · intro hz
    have h : cohomologyPullback (subsetInclusion X U) n z = 0 := by
      rw [SingularHomotopy.cohomologyPullback_eq_of_homotopy H,
        cohomologyPullback_comp, ModuleCat.comp_apply, hz, map_zero]
    obtain ⟨w, rfl⟩ := descends (Set.range i) hc U hU hi z h
    have hq : q = pinch (Set.range i) ≫ TopCat.ofHom ⟨e, e.continuous⟩ := by
      ext x : 1
      exact (he x).symm
    let d := SingularHomotopy.homeomorphIso e n
    refine ⟨d.inv w, ?_⟩
    rw [hq, cohomologyPullback_comp, ModuleCat.comp_apply]
    change cohomologyPullback (pinch (Set.range i)) n (d.hom (d.inv w)) = _
    rw [← ModuleCat.comp_apply d.inv d.hom, d.inv_hom_id]
    rfl

/-- Exactness at the middle homology group follows from descent and
singular evaluation duality. -/
theorem push_kernel (hn : n ≠ 0) :
    LinearMap.ker (push q n) = LinearMap.range (push i n) := by
  rw [← Subspace.dualAnnihilator_inj, ← LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    ← LinearMap.ker_dualMap_eq_dualAnnihilator_range]
  ext φ
  obtain ⟨z, rfl⟩ := (evaluation X n).surjective φ
  have h : (push i n).dualMap (evaluation X n z) = evaluation T n (cohomologyPullback i n z) :=
    LinearMap.ext fun x ↦ (natural i n z x).symm
  rw [LinearMap.mem_ker, h, map_eq_zero_iff _ (evaluation T n).injective,
    ← descends_iff_restriction_zero i q hc hU hi r H e he hn]
  exact SingularSpecialization.descends_iff q z

/-- To lift a specialization kernel, it suffices to realize generators on
the space being collapsed after pushing them into X. The comparison D
only has to be injective. -/
theorem kernel_lift_of_generators (hn : n ≠ 0) {V Z : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup Z] [Module ℚ Z]
    (D : V →ₗ[ℚ] Homology X n) (hD : Function.Injective D)
    (cl : Z →ₗ[ℚ] V) (G : Set (Homology T n)) (hG : Submodule.span ℚ G = ⊤)
    (realize : ∀ g ∈ G, ∃ c, D (cl c) = push i n g) :
    LinearMap.ker ((push q n).comp D) ≤ LinearMap.range cl := by
  have hs : Submodule.span ℚ G ≤ (LinearMap.range (D.comp cl)).comap (push i n) :=
    Submodule.span_le.mpr fun g hg ↦ realize g hg
  rw [hG] at hs
  intro z hz
  have hk : D z ∈ LinearMap.ker (push q n) := hz
  rw [push_kernel i q hc hU hi r H e he hn] at hk
  obtain ⟨g, hg⟩ := hk
  obtain ⟨c, hc'⟩ := hs (show g ∈ (⊤ : Submodule ℚ (Homology T n)) from trivial)
  exact ⟨c, hD (hc'.trans hg)⟩

end HodgeConjecture.PinchDescent
