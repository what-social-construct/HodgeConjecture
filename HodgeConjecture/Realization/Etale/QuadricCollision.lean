module

public import HodgeConjecture.Realization.Etale.ChartExchange
public import HodgeConjecture.Realization.Etale.QuadricCharts

/-!
# The collision of two affine points with a common coordinate

We test only restrictions of global degree-two classes in the kernel of
the diagonal. On the first corner the diagonal gives a section of the
coordinate projection. Its graph detects the entire collision condition.

This uses split descent for pullbacks in cohomology. It does not require a
faithfully flat descent statement for higher cohomology groups.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleRuling

open AlgebraicGeometry CategoryTheory Opposite EtaleCohomology CategoryTheory.Limits
open EtaleLine

open QuadricEtale

@[reassoc]
theorem corner_fst (i j : Bool) :
    corner i j ≫ pullback.fst pL pL = pullback.snd pA pA ≫ chartMap i := by
  cases i <;> cases j <;>
    simp [corner, patch, left, right, baseMap, chartMap]

@[reassoc]
theorem corner_snd (i j : Bool) :
    corner i j ≫ pullback.snd pL pL = pullback.fst pA pA ≫ chartMap j := by
  cases i <;> cases j <;>
    simp [corner, patch, left, right, baseMap, chartMap]

abbrev j₀ := corner false false
abbrev π₀ := pullback.fst pA pA
abbrev δ₀ := pullback.diagonal pA
abbrev Δ := QuadricFixedDiagonal.diagonal ℂ

theorem diagonal_corner : δ₀ ≫ j₀ = chartMap false ≫ Δ := by
  apply pullback.hom_ext
  · rw [Category.assoc, corner_fst, Category.assoc, pullback.diagonal_fst,
      pullback.diagonal_snd_assoc, Category.comp_id]
  · rw [Category.assoc, corner_snd, Category.assoc, pullback.diagonal_snd,
      pullback.diagonal_fst_assoc, Category.comp_id]

theorem corner_transport (i j : Bool) : ∃ f : quadric ⟶ quadric, j₀ ≫ f = corner i j := by
  obtain ⟨f, hf, hf'⟩ := chart_transport i
  obtain ⟨g, hg, hg'⟩ := chart_transport j
  refine ⟨pullback.lift (pullback.fst pL pL ≫ f) (pullback.snd pL pL ≫ g)
    (by rw [Category.assoc, Category.assoc, hf', hg', pullback.condition]), ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, corner_fst_assoc, hf, corner_fst]
  · rw [Category.assoc, pullback.lift_snd, corner_snd_assoc, hg, corner_snd]

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Testing the full fiber product is equivalent to testing the graph of
the section followed contravariantly by projection. -/
theorem collision_iff_graph (i : ℕ) {X Y : Scheme.{0}} (p : X ⟶ Y) (s : Y ⟶ X)
    (hs : s ≫ p = 𝟙 Y) (x : E ℓ i X) :
    res ℓ i (pullback.fst p p) x = res ℓ i (pullback.snd p p) x ↔
      x = res ℓ i p (res ℓ i s x) := by
  constructor
  · intro h
    let g : X ⟶ pullback p p := pullback.lift (𝟙 X) (p ≫ s)
      (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
    have he := congrArg (res ℓ i g) h
    rw [res_res, res_res, show g ≫ pullback.fst p p = 𝟙 X from pullback.lift_fst _ _ _,
      show g ≫ pullback.snd p p = p ≫ s from pullback.lift_snd _ _ _,
      ← res_res ℓ i p s, res, op_id, CategoryTheory.Functor.map_id] at he
    exact he
  · intro h
    conv_lhs => rw [h]
    conv_rhs => rw [h]
    rw [res_res, res_res ℓ i (pullback.snd p p) p, pullback.condition]

/-- The two points in the plane have a common first coordinate, which
is the second ruling in our chart convention. -/
def Collision (x : E ℓ 2 quadric) : Prop :=
  res ℓ 2 (pullback.fst π₀ π₀) (res ℓ 2 j₀ x) =
    res ℓ 2 (pullback.snd π₀ π₀) (res ℓ 2 j₀ x)

theorem collision_iff (x : E ℓ 2 quadric) :
    Collision ℓ x ↔ res ℓ 2 j₀ x =
      res ℓ 2 π₀ (res ℓ 2 (chartMap false) (res ℓ 2 Δ x)) := by
  unfold Collision
  rw [collision_iff_graph ℓ 2 π₀ δ₀ (pullback.diagonal_fst _),
    res_res ℓ 2 δ₀ j₀, diagonal_corner, ← res_res ℓ 2 (chartMap false) Δ]

theorem collision_iff_zero (x : E ℓ 2 quadric) (hx : res ℓ 2 Δ x = 0) :
    Collision ℓ x ↔ res ℓ 2 j₀ x = 0 := by
  rw [collision_iff, hx, map_zero, map_zero]

/-- Collision only for classes that vanish on the diagonal. -/
def ResidualCollision : Prop :=
  ∀ x : E ℓ 2 quadric, res ℓ 2 Δ x = 0 → Collision ℓ x

private theorem res_id (X : Scheme.{0}) (x : E ℓ 2 X) : res ℓ 2 (𝟙 X) x = x := by
  rw [res, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- A projector onto the kernel of diagonal restriction, split using the second ruling. -/
def residual : E ℓ 2 quadric →+ E ℓ 2 quadric :=
  AddMonoidHom.id _ - (res ℓ 2 (pullback.snd pL pL)).hom.comp (res ℓ 2 Δ).hom

theorem residual_apply (x : E ℓ 2 quadric) :
    residual ℓ x = x - res ℓ 2 (pullback.snd pL pL) (res ℓ 2 Δ x) := rfl

theorem diagonal_residual (x : E ℓ 2 quadric) : res ℓ 2 Δ (residual ℓ x) = 0 := by
  rw [residual_apply, map_sub, res_res ℓ 2 Δ (pullback.snd pL pL),
    show Δ ≫ pullback.snd pL pL = 𝟙 line from pullback.diagonal_snd _, res_id, sub_self]

theorem residual_idempotent (x : E ℓ 2 quadric) :
    residual ℓ (residual ℓ x) = residual ℓ x := by
  rw [residual_apply, diagonal_residual, map_zero, sub_zero]

theorem collision_iff_residual_zero (x : E ℓ 2 quadric) :
    Collision ℓ x ↔ res ℓ 2 j₀ (residual ℓ x) = 0 := by
  rw [collision_iff, residual_apply, map_sub, sub_eq_zero,
    res_res ℓ 2 j₀ (pullback.snd pL pL), corner_snd, ← res_res ℓ 2 π₀ (chartMap false)]

theorem residualCollision_iff_all :
    ResidualCollision ℓ ↔ ∀ x : E ℓ 2 quadric, Collision ℓ x := by
  constructor
  · intro h x
    have hz := diagonal_residual ℓ x
    exact (collision_iff_residual_zero ℓ x).mpr
      ((collision_iff_zero ℓ _ hz).mp (h _ hz))
  · exact fun h x _ ↦ h x

/-- Testing the first ruling forces even the restriction of the line
class to vanish. Evaluate at the section with second coordinate one. -/
private theorem line_zero (h : ∀ x : E ℓ 2 quadric, Collision ℓ x) (a : E ℓ 2 line) :
    res ℓ 2 (chartMap false) a = 0 := by
  have he := (collision_iff ℓ _).mp (h (res ℓ 2 (pullback.fst pL pL) a))
  rw [res_res, corner_fst, res_res ℓ 2 Δ (pullback.fst pL pL),
    show Δ ≫ pullback.fst pL pL = 𝟙 line from pullback.diagonal_fst _, res_id] at he
  have e := congrArg (res ℓ 2 (atOneA pA)) he
  have hs : atOneA pA ≫ pullback.snd pA pA =
      pA ≫ oneG ≫ projectiveLineOverlapYInclusion ℂ := by
    simp [atOneA, atOne, fromY, baseMap]
  have hz : Subsingleton (E ℓ 2 pt) := QuadricEtale.point ℓ 1
  have hzero (f : pt ⟶ line) : res ℓ 2 f a = 0 := hz.elim _ _
  rw [res_res, ← Category.assoc, hs, Category.assoc, ← res_res ℓ 2 pA,
    hzero, map_zero, res_res ℓ 2 (atOneA pA) π₀, atOneA_fst, res_id] at e
  exact e.symm

/-- The only chart used in the collision test is the first one. -/
theorem primeBound_iff_corner :
    PrimeQuadricBound ℓ ↔ ∀ x : E ℓ 2 quadric, res ℓ 2 j₀ x = 0 := by
  rw [primeBound_iff_chartZero]
  constructor
  · exact fun h x ↦ h x false false
  · intro h x i j
    obtain ⟨f, hf⟩ := corner_transport i j
    rw [← hf, ← res_res]
    exact h _

theorem primeBound_iff_residualCollision : PrimeQuadricBound ℓ ↔ ResidualCollision ℓ := by
  rw [primeBound_iff_corner]
  constructor
  · exact fun h x hx ↦ (collision_iff_zero ℓ x hx).mpr (h x)
  · intro h x
    have ha := (residualCollision_iff_all ℓ).mp h
    rw [(collision_iff ℓ x).mp (ha x), line_zero ℓ ha, map_zero]

theorem kummerPair_surjective_iff_residualCollision :
    Function.Surjective (kummerPair ℓ 1) ↔ ResidualCollision ℓ :=
  (primeBound_iff_kummerPair_surjective ℓ).symm.trans (primeBound_iff_residualCollision ℓ)

theorem normalized_vanishing_line_of_collision (h : ResidualCollision ℓ) :
    LinearMap.range (swap ℓ - 1) = LinearMap.ker (restrict ℓ) ∧
    LinearMap.ker (restrict ℓ) = Submodule.span ℚ_[ℓ] {normalizedCycle ℓ} ∧
    normalizedCycle ℓ ≠ 0 :=
  normalized_vanishing_line_of_prime ℓ ((primeBound_iff_residualCollision ℓ).mpr h)

end HodgeConjecture.EtaleRuling
