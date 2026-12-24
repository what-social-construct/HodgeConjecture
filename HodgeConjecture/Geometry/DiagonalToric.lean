module

public import HodgeConjecture.Geometry.DiagonalWeights
public import HodgeConjecture.Geometry.ProjectiveToricOpen
import Mathlib.Tactic.Abel

/-!
# The projective model of the diagonal conjugation weights

The weight of (i,j) is eⱼ − eᵢ. The diagonal pairs give a single
homogeneous coordinate h. Inverting h and taking degree zero gives
the group algebra of the sum-zero lattice, the character lattice of
the diagonal torus modulo common scalars.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.DiagonalToric

open AlgebraicGeometry CategoryTheory ProjectiveToric DiagonalWeights
open HomogeneousLocalization

universe u

variable (k : Type u) [Field k] (I : Type u) [DecidableEq I]

/-- The projective scheme for all ordered pairs. With no labels the
generating set is empty. A label below supplies a diagonal chart. -/
abbrev variety := model (weight (I := I)) k

abbrev Ring := CoordinateRing (weight (I := I)) k

abbrev grades := grading (weight (I := I)) k

abbrev Lattice := Submodule.span ℤ (Set.range (weight (I := I)))

variable {I}

def entry (i j : I) : Ring k I := coordinate weight k (i,j)

theorem entry_mem (i j : I) : entry k i j ∈ grades k I 1 :=
  coordinate_mem _ _ _

theorem diagonal_eq (i j : I) : entry k i i = entry k j j := by
  have h : generator weight (i,i) = generator weight (j,j) := by
    apply Subtype.ext
    exact Prod.ext rfl (by simp [generator])
  exact congrArg (fun m ↦ AddMonoidAlgebra.single m 1) h

/-- The rank-one relations of the projective orbit. -/
theorem rectangle (i j l m : I) :
    entry k i j * entry k l m = entry k i m * entry k l j := by
  have he : generator weight (i,j) + generator weight (l,m) =
      generator weight (i,m) + generator weight (l,j) := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    change weight (i,j) + weight (l,m) = weight (i,m) + weight (l,j)
    simp only [weight]
    abel
  simp only [entry, coordinate, AddMonoidAlgebra.single_mul_single, he]

theorem opposite (b i j : I) : entry k i j * entry k j i = entry k b b ^ 2 := by
  rw [rectangle, diagonal_eq k i b, diagonal_eq k j b, sq]

theorem evaluate_entry [Fintype I] (t : I → kˣ) (i j : I) :
    evaluate weight k t (entry k i j) = (t j : k) / (t i : k) := by
  rw [entry, evaluate_coordinate, eval_weight, Units.val_div_eq_div_val]

variable (I)

/-- Forget homogeneous degree. The remaining exponent lies in the
integral span of the differences. -/
def exponent : semigroup (weight (I := I)) →+ Lattice I where
  toFun x := ⟨x.val.2, by
    rcases x with ⟨x,hx⟩
    change x.2 ∈ Lattice I
    change x ∈ AddSubmonoid.closure _ at hx
    induction hx using AddSubmonoid.closure_induction with
    | mem _ h =>
      obtain ⟨p,rfl⟩ := h
      exact Submodule.subset_span ⟨p,rfl⟩
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂⟩
  map_zero' := rfl
  map_add' _ _ := rfl

variable {I}

theorem exponent_diagonal (b : I) : exponent I (generator weight (b,b)) = 0 :=
  Subtype.ext (weight_self _)

/-- Both orientations are available, so the monoid of dehomogenized
weights already contains every integral character of the quotient torus. -/
theorem exponent_surjective [Fintype I] (b : I) : Function.Surjective (exponent I) := by
  intro x
  have step (i : I) (z : ℤ) : ∃ m, (exponent I m).val = z • weight (b,i) := by
    cases z with
    | ofNat n =>
      refine ⟨n • generator weight (b,i), ?_⟩
      rw [map_nsmul]
      simp only [Int.ofNat_eq_natCast, natCast_zsmul]
      rfl
    | negSucc n =>
      refine ⟨(n+1) • generator weight (i,b), ?_⟩
      rw [map_nsmul]
      change (n+1) • weight (i,b) = _
      rw [Int.negSucc_eq, neg_smul, ← Nat.cast_succ, natCast_zsmul, ← smul_neg]
      simp [weight]
  choose m hm using fun i ↦ step i (x.val i)
  refine ⟨∑ i, m i, ?_⟩
  rw [map_sum]
  apply Subtype.ext
  simp only [Submodule.coe_sum, hm]
  exact expand b x.val ((mem_span_weight_iff _).mp x.property)

variable (I)

/-- Map homogeneous coordinates to the group algebra by putting h = 1. -/
def dehom : Ring k I →+* AddMonoidAlgebra k (Lattice I) :=
  AddMonoidAlgebra.mapDomainRingHom k (exponent I)

variable {I}

theorem dehom_single (m : semigroup (weight (I := I))) (c : k) :
    dehom k I (AddMonoidAlgebra.single m c) = AddMonoidAlgebra.single (exponent I m) c :=
  AddMonoidAlgebra.mapDomain_single

theorem dehom_diagonal (b : I) : dehom k I (entry k b b) = 1 := by
  rw [entry, coordinate, dehom_single, exponent_diagonal]
  rfl

/-- Forgetting the degree is injective on the support of any one
homogeneous element, even though it identifies different powers of h. -/
theorem dehom_zero {d : ℕ} {x : Ring k I} (hx : x ∈ grades k I d)
    (hz : dehom k I x = 0) : x = 0 := by
  have hi : Set.InjOn (exponent I) (x.coeff.support : Set _) := by
    intro y hy z hz he
    exact Subtype.ext (Prod.ext ((hx y hy).trans (hx z hz).symm) (congrArg Subtype.val he))
  apply AddMonoidAlgebra.ext
  ext m
  by_cases hm : m ∈ x.coeff.support
  · have he := Finsupp.mapDomain_apply' (x.coeff.support : Set _) x.coeff
      (Set.Subset.refl _) hi (a := m) hm
    change (dehom k I x).coeff (exponent I m) = x.coeff m at he
    rw [hz] at he
    exact he.symm
  · exact Finsupp.notMem_support_iff.mp hm

def chartMap (b : I) :
    Away (grades k I) (entry k b b) →+* AddMonoidAlgebra k (Lattice I) :=
  (Localization.awayLift (dehom k I) (entry k b b)
    ((dehom_diagonal k b).symm ▸ isUnit_one)).comp
      (algebraMap (Away (grades k I) (entry k b b)) (Localization.Away (entry k b b)))

theorem chartMap_mk (b : I) (n : ℕ) (x : Ring k I) (hx : x ∈ grades k I (n • 1)) :
    chartMap k b (Away.mk (grades k I) (entry_mem k b b) n x hx) = dehom k I x := by
  have hv : dehom k I (entry k b b) * 1 = 1 := by rw [mul_one, dehom_diagonal]
  simp only [chartMap, RingHom.coe_comp, Function.comp_apply,
    HomogeneousLocalization.algebraMap_apply, Away.val_mk]
  rw [Localization.awayLift_mk (hv := hv), one_pow, mul_one]

theorem chartMap_injective (b : I) : Function.Injective (chartMap k b) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨n,x,hx,rfl⟩ := Away.mk_surjective (grades k I) (entry_mem k b b) z
  rw [chartMap_mk] at hz
  obtain rfl := dehom_zero k hx hz
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk, HomogeneousLocalization.val_zero, Localization.mk_zero]

theorem chartMap_surjective [Fintype I] (b : I) : Function.Surjective (chartMap k b) := by
  intro y
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ hy hz =>
    obtain ⟨x,rfl⟩ := hy
    obtain ⟨w,rfl⟩ := hz
    exact ⟨x+w, map_add _ _ _⟩
  | single m c =>
    obtain ⟨p,rfl⟩ := exponent_surjective b m
    have h : AddMonoidAlgebra.single p c ∈ grades k I (degree weight p • 1) := by
      rw [smul_eq_mul, mul_one]
      exact AddMonoidAlgebra.single_mem_gradeBy (degree weight) p c
    exact ⟨Away.mk _ (entry_mem k b b) _ _ h, (chartMap_mk k b _ _ h).trans (dehom_single k p c)⟩

/-- The diagonal affine chart is the split torus with character lattice
the integer vectors of coordinate sum zero. -/
def chartEquiv [Fintype I] (b : I) :
    Away (grades k I) (entry k b b) ≃+* AddMonoidAlgebra k (Lattice I) :=
  RingEquiv.ofBijective (chartMap k b) ⟨chartMap_injective k b, chartMap_surjective k b⟩

/-- On the open where one diagonal coordinate is nonzero, all entries
are nonzero. The choice of label does not change this open. -/
theorem mem_chart_iff (b : I) (x : variety k I) :
    x ∈ Proj.basicOpen (grades k I) (entry k b b) ↔
      ∀ i j : I, x ∈ Proj.basicOpen (grades k I) (entry k i j) := by
  refine ⟨fun hx i j ↦ ?_, fun h ↦ h b b⟩
  have he := Proj.basicOpen_mul (grades k I) (entry k i j) (entry k j i)
  rw [opposite k b, Proj.basicOpen_pow _ _ 2 (by decide)] at he
  rw [he] at hx
  exact hx.1

/-- The actual open immersion of the torus into the projective model. -/
def torusInclusion [Fintype I] (b : I) :
    Spec (.of (AddMonoidAlgebra k (Lattice I))) ⟶ variety k I :=
  (Scheme.Spec.mapIso (chartEquiv k b).toCommRingCatIso.op).hom ≫
    Proj.awayι (grades k I) (entry k b b) (entry_mem k b b) Nat.zero_lt_one

instance [Fintype I] (b : I) : IsOpenImmersion (torusInclusion k b) := by
  unfold torusInclusion
  infer_instance

theorem torusInclusion_range [Fintype I] (b : I) :
    (torusInclusion k b).opensRange = Proj.basicOpen (grades k I) (entry k b b) := by
  unfold torusInclusion
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

instance [Fintype I] (b : I) : IsDominant (torusInclusion k b) := by
  refine ⟨?_⟩
  change Dense (torusInclusion k b).opensRange.carrier
  rw [torusInclusion_range]
  exact dense_coordinate weight k (b,b)

/-- The normalized coordinate Xᵢⱼ/h is the monomial of weight eⱼ − eᵢ
on the open torus. -/
theorem chartEquiv_entry [Fintype I] (b i j : I) :
    chartEquiv k b (Away.mk (grades k I) (entry_mem k b b) 1 (entry k i j)
      (by simpa using entry_mem k i j)) =
      AddMonoidAlgebra.single (exponent I (generator weight (i,j))) 1 := by
  change chartMap k b _ = _
  rw [chartMap_mk, entry, coordinate, dehom_single]

/-- Composition of arrows becomes multiplication of their characters
after the common diagonal coordinate is set to one. -/
theorem path_relation (b i j l : I) :
    entry k i j * entry k j l = entry k i l * entry k b b := by
  rw [rectangle, diagonal_eq k j b]

end HodgeConjecture.DiagonalToric

end
