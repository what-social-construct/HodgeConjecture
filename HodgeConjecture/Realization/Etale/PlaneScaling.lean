module

public import HodgeConjecture.Geometry.AffinePlaneContraction
public import HodgeConjecture.Realization.Etale.AffineOverlaps
public import HodgeConjecture.Realization.Etale.TowerComparison
public import HodgeConjecture.Realization.Etale.TowerBound
public import HodgeConjecture.Realization.Etale.PointVanishing
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Separating a plane class by pullbacks to affine three-space

At any finite level in positive degree, two distinct parameters give
copies of the plane group meeting only at zero. A single collision for
each class forces vanishing. It suffices that each individual family
of pullbacks has countable range. No comparison with singular cohomology is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleRuling

open AlgebraicGeometry CategoryTheory EtaleCohomology EtaleTate
open AffinePlaneContraction hiding plane

variable (ℓ : ℕ) [Fact ℓ.Prime] (d n : ℕ)

/-- The small-site pullback transported by the existing stage equivalences. -/
def smallPull {X Y : Scheme.{0}} (f : X ⟶ Y) : smallH ℓ d Y n →+ smallH ℓ d X n :=
  (stageEquiv ℓ d X n).toAddMonoidHom.comp
    ((stage ℓ d f n).hom.comp (stageEquiv ℓ d Y n).symm.toAddMonoidHom)

theorem smallPull_comp {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : smallH ℓ d Z n) :
    smallPull ℓ d n f (smallPull ℓ d n g x) = smallPull ℓ d n (f ≫ g) x := by
  simp only [smallPull, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply, stage_comp, AddCommGrpCat.comp_apply]

theorem smallPull_id {X : Scheme.{0}} (x : smallH ℓ d X n) :
    smallPull ℓ d n (𝟙 X) x = x := by
  change stageEquiv ℓ d X n (stage ℓ d (𝟙 X) n ((stageEquiv ℓ d X n).symm x)) = x
  rw [stage_id, AddCommGrpCat.id_apply, AddEquiv.apply_symm_apply]

/-- The original plane is the product of two affine charts. -/
def scalePull (t : ℂ) : smallH ℓ d plane n →+ smallH ℓ d space n :=
  smallPull ℓ d n (scale t ≫ planeIso.inv)

def slicePull (s t : ℂ) : smallH ℓ d space n →+ smallH ℓ d plane n :=
  smallPull ℓ d n (planeIso.hom ≫ slice s t)

theorem slicePull_left (s t : ℂ) (h : s ≠ t) (x : smallH ℓ d plane n) :
    slicePull ℓ d n s t (scalePull ℓ d n s x) = x := by
  rw [slicePull, scalePull, smallPull_comp, Category.assoc, ← Category.assoc (slice s t),
    slice_scale_left s t h, Category.id_comp, planeIso.hom_inv_id, smallPull_id]

theorem scalePull_injective (s : ℂ) : Function.Injective (scalePull ℓ d n s) :=
  Function.LeftInverse.injective (g := slicePull ℓ d n s (s + 1))
    (slicePull_left ℓ d n s (s + 1) (by simp))

theorem slicePull_right (s t : ℂ) (x : smallH ℓ (d + 1) plane n) :
    slicePull ℓ (d + 1) n s t (scalePull ℓ (d + 1) n t x) = 0 := by
  rw [slicePull, scalePull, smallPull_comp, Category.assoc, ← Category.assoc (slice s t),
    slice_scale_right, Category.assoc, ← Category.assoc planeIso.hom, ← smallPull_comp]
  have hz : Subsingleton (smallH ℓ (d + 1) (Spec (.of ℂ)) n) := by
    have : Subsingleton ((tower ℓ (d + 1) (Spec (.of ℂ))).obj n) :=
      point_subsingleton ℂ (mu ℓ n) d
    exact (stageEquiv ℓ (d + 1) _ n).surjective.subsingleton
  rw [hz.elim (smallPull ℓ (d + 1) n (origin ≫ planeIso.inv) x) 0, map_zero]

/-- The two images cannot meet away from the origin, even for unequal inputs. -/
theorem scalePull_eq_iff {s t : ℂ} (hst : s ≠ t) (x y : smallH ℓ (d + 1) plane n) :
    scalePull ℓ (d + 1) n s x = scalePull ℓ (d + 1) n t y ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hx := congrArg (slicePull ℓ (d + 1) n s t) h
    rw [slicePull_left ℓ _ _ s t hst, slicePull_right] at hx
    refine ⟨hx, (scalePull_injective ℓ _ _ t) ?_⟩
    rw [← h, hx, map_zero, map_zero]
  · rintro ⟨rfl, rfl⟩
    rw [map_zero, map_zero]

theorem scaleFamily_injective (x : smallH ℓ (d + 1) plane n) (hx : x ≠ 0) :
    Function.Injective (fun s : ℂ ↦ scalePull ℓ (d + 1) n s x) := by
  intro s t h
  by_contra hst
  exact hx ((scalePull_eq_iff ℓ d n hst x x).mp h).1

theorem scaleRange_countable_iff (x : smallH ℓ (d + 1) plane n) :
    (Set.range fun t : ℂ ↦ scalePull ℓ (d + 1) n t x).Countable ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    let f := fun t : ℂ ↦ scalePull ℓ (d + 1) n t x
    have : Countable (Set.range f) := h.to_subtype
    have hi : Function.Injective (Set.rangeFactorization f) :=
      fun _ _ e ↦ scaleFamily_injective ℓ d n x hx (congrArg Subtype.val e)
    exact (not_countable_iff.mpr (inferInstance : Uncountable ℝ))
      (hi.comp Complex.ofReal_injective).countable
  · rintro rfl
    simp

theorem plane_subsingleton_of_countable (h : Countable (smallH ℓ (d + 1) space n)) :
    Subsingleton (smallH ℓ (d + 1) plane n) := by
  apply subsingleton_of_forall_eq 0
  intro x
  exact (scaleRange_countable_iff ℓ d n x).mp (Set.to_countable _)

/-- Countability in one extra variable at level one gives vanishing
on the plane at every level in the same positive degree. -/
theorem plane_all_levels_of_countable (h : Countable (smallH ℓ (d + 1) space 1)) :
    Subsingleton (smallH ℓ (d + 1) plane n) := by
  have h₁ := plane_subsingleton_of_countable ℓ d 1 h
  obtain ⟨hfin, hcard⟩ := smallH_bound (planeIso.hom ≫ AffinePlaneContraction.point)
    ℓ (d + 1) 1 ⟨inferInstance, Finite.card_le_one_iff_subsingleton.mpr h₁⟩ n
  exact Finite.card_le_one_iff_subsingleton.mp (by rwa [one_pow] at hcard)

end HodgeConjecture.EtaleRuling
