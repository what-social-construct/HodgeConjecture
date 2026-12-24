module

public import HodgeConjecture.Geometry.MonomialAction
public import HodgeConjecture.Geometry.MonomialChart
public import HodgeConjecture.Geometry.DiagonalToric

/-!
# Translation on the dense diagonal torus

An equivariant evaluation of a graded ring at a degree-one coordinate
specializing to one gives a commuting square on schemes. For the
diagonal toric model, the evaluation forgets homogeneous degree and
the projective character action restricts to translation on the
group algebra of the sum-zero lattice.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

universe u

namespace HodgeConjecture.MonomialChart

variable {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    {σ ρ : Type u} [SetLike σ A] [AddSubgroupClass σ A] [SetLike ρ C] [AddSubgroupClass ρ C]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {ℬ : ℕ → ρ} [GradedRing ℬ]
    (f : A) (hf : f ∈ 𝒜 1) (φ : A →+* B) (hφ : φ f = 1)

/-- The morphism determined by a map sending a degree-one coordinate to one. -/
def specToProj : Spec (.of B) ⟶ Proj 𝒜 :=
  Spec.map (CommRingCat.ofHom (evaluateAway 𝒜 f φ hφ)) ≫
    Proj.awayι 𝒜 f hf Nat.zero_lt_one

/-- A commuting diagram of evaluations induces a commuting diagram on the schemes. -/
theorem specToProj_comp_map (g : 𝒜 →+*ᵍ ℬ)
    (hg : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map g)
    (ψ : C →+* D) (hψ : ψ (g f) = 1) (τ : B →+* D)
    (he : ∀ x, ψ (g x) = τ (φ x)) :
    specToProj ℬ (g f) (g.2 hf) ψ hψ ≫ Proj.map g hg =
      Spec.map (CommRingCat.ofHom τ) ≫ specToProj 𝒜 f hf φ hφ := by
  have hcomm :
      CommRingCat.ofHom (Away.map g f) ≫ CommRingCat.ofHom (evaluateAway ℬ (g f) ψ hψ) =
      CommRingCat.ofHom (evaluateAway 𝒜 f φ hφ) ≫ CommRingCat.ofHom τ := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    obtain ⟨n,x,hx,rfl⟩ := Away.mk_surjective 𝒜 hf a
    change evaluateAway ℬ (g f) ψ hψ (Away.map g f (Away.mk 𝒜 hf n x hx)) =
      τ (evaluateAway 𝒜 f φ hφ (Away.mk 𝒜 hf n x hx))
    rw [Away.map_mk, evaluateAway_mk, evaluateAway_mk, he]
  unfold specToProj
  rw [Category.assoc, Proj.awayι_comp_map, ← Category.assoc, ← Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp, hcomm]

section Monoid

open AddMonoidAlgebra MonomialAction

variable {M L : Type u} [AddCommMonoid M] [AddCommMonoid L]
    (d : M →+ ℕ) (w : M →+ L) (s : M) (hs : d s = 1) (hz : w s = 0)
    (R : Type u) [CommRing R]

include hz in
theorem mapDomain_coordinate : mapDomainRingHom R w (single s 1) = 1 := by
  change mapDomain w (single s 1 : AddMonoidAlgebra R M) = _
  rw [mapDomain_single, hz]
  rfl

/-- Parametrize a projective monoid scheme by its weights using a
degree-one coordinate of weight zero. -/
def torusMap : Spec (.of (AddMonoidAlgebra R L)) ⟶ Proj (MonomialAction.grades d R) :=
  specToProj (MonomialAction.grades d R) (single s 1) (hs ▸ single_mem_gradeBy d s (1 : R))
    (mapDomainRingHom R w) (mapDomain_coordinate w s hz R)

variable {R} {S : Type u} [CommRing S] (p : R →+* S) (χ : Multiplicative L →* Sˣ)

/-- The map on the weight ring for an arbitrary base change and character. -/
def translate := (scale χ).toRingHom.comp (mapRingHom L p)

theorem translate_single (l : L) (r : R) :
    translate p χ (single l r) = single l (p r * χ (.ofAdd l)) := by
  change scale χ (mapRingHom L p (single l r)) = _
  rw [mapRingHom_single,scale_single]

theorem translate_id (χ : Multiplicative L →* Rˣ) :
    translate (RingHom.id R) χ = (scale χ).toRingHom := by
  apply RingHom.ext
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | single m c =>
    rw [translate_single, RingHom.id_apply]
    exact (scale_single χ m c).symm

theorem mapDomain_gradedMap (x : AddMonoidAlgebra R M) :
    mapDomainRingHom S w (gradedMap d p (χ.comp w.toMultiplicative) x) =
      translate p χ (mapDomainRingHom R w x) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | single m c =>
    change mapDomain w (gradedMap d p (χ.comp w.toMultiplicative) (single m c)) =
      translate p χ (mapDomain w (single m c))
    rw [gradedMap_single, mapDomain_single, mapDomain_single, translate_single]
    rfl

include hz in
theorem gradedMap_coordinate :
    gradedMap d p (χ.comp w.toMultiplicative) (single s 1) = single s 1 := by
  rw [gradedMap_single, map_one, one_mul]
  change AddMonoidAlgebra.single _ (χ (.ofAdd (w s)) : S) = _
  rw [hz]
  change AddMonoidAlgebra.single _ (χ 1 : S) = _
  rw [map_one, Units.val_one]

theorem specToProj_eq_torusMap {x : AddMonoidAlgebra R M}
    (hx : x ∈ MonomialAction.grades d R 1) (hd : mapDomainRingHom R w x = 1)
    (he : x = single s 1) :
    specToProj (MonomialAction.grades d R) x hx (mapDomainRingHom R w) hd =
      torusMap d w s hs hz R := by
  subst x
  rfl

/-- The projective character action agrees with translation of weights,
compatibly with arbitrary change of coefficient ring. -/
theorem torusMap_projMap :
    torusMap d w s hs hz S ≫ projMap d p (χ.comp w.toMultiplicative) =
      Spec.map (CommRingCat.ofHom (translate p χ)) ≫ torusMap d w s hs hz R := by
  have he := gradedMap_coordinate d w s hz p χ
  have h := specToProj_comp_map (MonomialAction.grades d R) (single s 1)
    (hs ▸ single_mem_gradeBy d s (1 : R)) (mapDomainRingHom R w) (mapDomain_coordinate w s hz R)
    (gradedMap d p (χ.comp w.toMultiplicative))
    (irrelevant_le _ _ _) (mapDomainRingHom S w)
    (by rw [he, mapDomain_coordinate w s hz]) (translate p χ) (mapDomain_gradedMap d w p χ)
  rw [specToProj_eq_torusMap d w s hs hz _ _ he,
    specToProj_eq_torusMap d w s hs hz _ _ rfl] at h
  exact h

end Monoid

end HodgeConjecture.MonomialChart

namespace HodgeConjecture.DiagonalToric

open DiagonalWeights ProjectiveToric MonomialChart

variable (k : Type u) [Field k] {I : Type u} [DecidableEq I]

variable [Fintype I]

/-- The universal parametrization specializes to the dense open immersion. -/
theorem torusMap_eq_torusInclusion (b : I) :
    torusMap (degree weight) (exponent I) (generator weight (b,b)) rfl
      (exponent_diagonal b) k = torusInclusion k b := rfl

/-- The projective character action agrees with translation on the open torus. -/
theorem torusInclusion_act (b : I) (χ : Multiplicative (Lattice I) →* kˣ) :
    torusInclusion k b ≫ MonomialAction.act (degree weight)
      (χ.comp (exponent I).toMultiplicative) =
    Spec.map (CommRingCat.ofHom (MonomialAction.scale χ).toRingHom) ≫ torusInclusion k b := by
  have h := torusMap_projMap (degree weight) (exponent I) (generator weight (b,b)) rfl
    (exponent_diagonal b) (RingHom.id k) χ
  rw [torusMap_eq_torusInclusion, translate_id] at h
  exact h

end HodgeConjecture.DiagonalToric

end
