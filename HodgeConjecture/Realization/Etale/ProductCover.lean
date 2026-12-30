module

public import HodgeConjecture.Realization.Etale.LineClutch
public import HodgeConjecture.Geometry.ProjectiveLineProductAffineChart

/-!
# Two charts on a product with the projective line

The same cover will be used over an affine line, a punctured affine
line and a projective line. Its overlap has the chosen point t = 1.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleRuling

open AlgebraicGeometry CategoryTheory Opposite EtaleCohomology CategoryTheory.Limits
open EtaleLine

abbrev pt := Spec (CommRingCat.of ℂ)
abbrev line := projectiveLine ℂ
abbrev pL : line ⟶ pt := projectiveLine ℂ ↘ pt
abbrev pA : Chart ⟶ pt := projectiveLineAffineStructureMorphism ℂ
abbrev pG : Overlap ⟶ pt := projectiveLinePuncturedChart ℂ ≫ pA

theorem overY : projectiveLineOverlapYInclusion ℂ ≫ pA = pG := by
  have h := congrArg (fun f ↦ f ≫ pL) (projectiveLineOverlap_isPullback ℂ).w
  rw [Category.assoc, Category.assoc, show projectiveLineXChart ℂ ≫ pL = pA from
    projectiveLineXChart_comp_structureMorphism ℂ,
    show projectiveLineYChart ℂ ≫ pL = pA from projectiveLineYChart_comp_structureMorphism ℂ] at h
  exact h.symm

section
variable {B U V : Scheme.{0}} (b : B ⟶ pt) {u : U ⟶ pt} {v : V ⟶ pt}

/-- Map on the second factor. -/
abbrev baseMap (f : U ⟶ V) (hf : f ≫ v = u) : pullback b u ⟶ pullback b v :=
  pullback.map _ _ _ _ (𝟙 _) f (𝟙 _) (by simp) (by simp [hf])

theorem baseMap_pb (f : U ⟶ V) (hf : f ≫ v = u) :
    IsPullback (baseMap b f hf) (pullback.snd b u) (pullback.snd b v) f := by
  refine IsPullback.of_right ?_ (by simp [baseMap]) (IsPullback.of_hasPullback b v)
  rw [show baseMap b f hf ≫ pullback.fst b v = pullback.fst b u by simp [baseMap], hf]
  exact IsPullback.of_hasPullback b u

abbrev left := baseMap b (projectiveLineXChart ℂ)
  (projectiveLineXChart_comp_structureMorphism ℂ)
abbrev right := baseMap b (projectiveLineYChart ℂ)
  (projectiveLineYChart_comp_structureMorphism ℂ)

abbrev fromX : pullback b pG ⟶ pullback b pA :=
  baseMap b (projectiveLinePuncturedChart ℂ) rfl
abbrev fromY : pullback b pG ⟶ pullback b pA :=
  baseMap b (projectiveLineOverlapYInclusion ℂ) overY

def coverSquare : Square Scheme.{0} where
  f₁₂ := fromX b
  f₁₃ := fromY b
  f₂₄ := left b
  f₃₄ := right b
  fac := by
    apply pullback.hom_ext
    · simp [left, right, fromX, fromY, baseMap]
    · simp only [Category.assoc, left, right, fromX, fromY, baseMap,
        pullback.lift_snd, pullback.lift_snd_assoc]
      exact congrArg (pullback.snd b pG ≫ ·) (projectiveLineOverlap_isPullback ℂ).w

instance left_mono : Mono (coverSquare b).f₂₄ := by
  change Mono (left b)
  unfold left baseMap
  infer_instance

instance right_mono : Mono (coverSquare b).f₃₄ := by
  change Mono (right b)
  unfold right baseMap
  infer_instance

theorem coverSquare_pb : (coverSquare b).IsPullback := by
  change IsPullback (fromX b) (fromY b) (left b) (right b)
  refine IsPullback.of_bot ?_ (coverSquare b).fac
    (baseMap_pb b _ (projectiveLineYChart_comp_structureMorphism ℂ))
  rw [show fromY b ≫ pullback.snd b pA =
    pullback.snd b pG ≫ projectiveLineOverlapYInclusion ℂ by simp [fromY, baseMap],
    show left b ≫ pullback.snd b pL = pullback.snd b pA ≫ projectiveLineXChart ℂ by
      simp [left, baseMap]]
  exact (baseMap_pb b (projectiveLinePuncturedChart ℂ) (v := pA) (u := pG) rfl).paste_vert
    (projectiveLineOverlap_isPullback ℂ)

theorem coverSquare_mem :
    Sieve.ofTwoArrows (coverSquare b).f₂₄ (coverSquare b).f₃₄ ∈
      Scheme.etaleTopology (coverSquare b).X₄ := by
  refine Scheme.etaleTopology.superset_covering ?_
    (Scheme.etaleTopology.pullback_stable (pullback.snd b pL) charts_cover)
  rintro T f ⟨_, g, _, ⟨i⟩, h⟩
  cases i
  · have hp := baseMap_pb b _ (projectiveLineXChart_comp_structureMorphism ℂ)
    exact ⟨_, hp.lift f g h.symm, _, ⟨WalkingPair.left⟩, hp.lift_fst _ _ _⟩
  · have hp := baseMap_pb b _ (projectiveLineYChart_comp_structureMorphism ℂ)
    exact ⟨_, hp.lift f g h.symm, _, ⟨WalkingPair.right⟩, hp.lift_fst _ _ _⟩

end

/-- A common point on both affine charts. -/
def oneG : pt ⟶ Overlap :=
  Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ (RingHom.id ℂ) (1 : ℂˣ)))

theorem pG_eq : pG = Spec.map (CommRingCat.ofHom (algebraMap ℂ (LaurentPolynomial ℂ))) := by
  unfold pG projectiveLinePuncturedChart pA projectiveLineAffineStructureMorphism
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun a ↦ Polynomial.toLaurent_C a)

theorem oneG_over : oneG ≫ pG = 𝟙 pt := by
  rw [pG_eq, oneG, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext a
  exact LaurentPolynomial.eval₂_C (RingHom.id ℂ) (1 : ℂˣ) a

abbrev atOne {B : Scheme.{0}} (b : B ⟶ pt) : B ⟶ pullback b pG :=
  pullback.lift (𝟙 B) (b ≫ oneG) (by rw [Category.assoc, oneG_over, Category.id_comp, Category.comp_id])

abbrev atOneA {B : Scheme.{0}} (b : B ⟶ pt) : B ⟶ pullback b pA :=
  atOne b ≫ fromY b

theorem atOneA_fst {B : Scheme.{0}} (b : B ⟶ pt) :
    atOneA b ≫ pullback.fst b pA = 𝟙 B := by
  simp [atOneA, atOne, fromY, baseMap]

end HodgeConjecture.EtaleRuling
