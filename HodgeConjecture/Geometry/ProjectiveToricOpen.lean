module

public import HodgeConjecture.Geometry.ProjectiveToric

/-!
# The generic point and coordinate opens of a projective toric model

A single generator witnesses that the homogeneous zero ideal is relevant.
This prime belongs to every coordinate open at once. The density argument
does not require distinct generators or any finiteness assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.ProjectiveToric

open AlgebraicGeometry

universe u

variable {B I : Type u} (a : B → I → ℤ) (k : Type u) [Field k]

theorem coordinate_ne_zero (b : B) : coordinate a k b ≠ 0 := by
  intro h
  have e := congrArg (fun x : CoordinateRing a k ↦ x.coeff (generator a b)) h
  simp [coordinate] at e

/-- The homogeneous zero ideal, relevant since there is a nonzero degree-one coordinate. -/
def zeroPrime (b : B) : ProjectiveSpectrum (grading a k) where
  asHomogeneousIdeal := ⊥
  isPrime := Ideal.isPrime_bot
  not_irrelevant_le := by
    intro h
    exact coordinate_ne_zero a k b (Ideal.mem_bot.mp
      (h (HomogeneousIdeal.mem_irrelevant_of_mem (grading a k) Nat.zero_lt_one
        (coordinate_mem a k b))))

theorem zeroPrime_generic (b : B) :
    IsGenericPoint (zeroPrime a k b) (Set.univ : Set (model a k)) := by
  apply Set.eq_univ_of_forall
  intro x
  apply (ProjectiveSpectrum.le_iff_mem_closure (grading a k) (zeroPrime a k b) x).mp
  exact (bot_le : (⊥ : HomogeneousIdeal (grading a k)) ≤ x.asHomogeneousIdeal)

theorem zeroPrime_mem_basicOpen_iff (b : B) (f : CoordinateRing a k) :
    zeroPrime a k b ∈ Proj.basicOpen (grading a k) f ↔ f ≠ 0 :=
  not_congr Ideal.mem_bot

theorem dense_of_mem_zeroPrime (b : B) {S : Set (model a k)} (h : zeroPrime a k b ∈ S) :
    Dense S := by
  have hd : Dense ({zeroPrime a k b} : Set (model a k)) :=
    dense_iff_closure_eq.mpr (zeroPrime_generic a k b).def
  exact hd.mono (Set.singleton_subset_iff.mpr h)

theorem zeroPrime_mem_coordinate (b c : B) :
    zeroPrime a k b ∈ Proj.basicOpen (grading a k) (coordinate a k c) :=
  (zeroPrime_mem_basicOpen_iff a k b _).mpr (coordinate_ne_zero a k c)

theorem nonempty_coordinate (b : B) :
    (Proj.basicOpen (grading a k) (coordinate a k b)).carrier.Nonempty :=
  ⟨zeroPrime a k b, zeroPrime_mem_coordinate a k b b⟩

theorem dense_coordinate (b : B) :
    Dense (Proj.basicOpen (grading a k) (coordinate a k b)).carrier :=
  dense_of_mem_zeroPrime a k b (zeroPrime_mem_coordinate a k b b)

theorem dominant_coordinate (b : B) :
    IsDominant (Proj.awayι (grading a k) (coordinate a k b) (coordinate_mem a k b)
      Nat.zero_lt_one) := by
  refine ⟨?_⟩
  change Dense (Proj.awayι (grading a k) (coordinate a k b) (coordinate_mem a k b)
    Nat.zero_lt_one).opensRange.carrier
  rw [Proj.opensRange_awayι]
  exact dense_coordinate a k b

/-- The locus where every coordinate is nonzero is dense. -/
theorem dense_all_coordinates (b : B) :
    Dense {x : model a k | ∀ c, x ∈ Proj.basicOpen (grading a k) (coordinate a k c)} :=
  dense_of_mem_zeroPrime a k b (zeroPrime_mem_coordinate a k b)

end HodgeConjecture.ProjectiveToric

end
