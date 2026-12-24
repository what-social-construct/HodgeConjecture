module

public import HodgeConjecture.Geometry.DiagonalVertex

/-!
# A square-zero tangent vector at a diagonal toric vertex

At the vertex i→j the coordinate ray has height zero. Give the two
height-one directions through a third label a the same square-zero
value. Two positive heights then have zero product. This defines a
map on the actual monoid algebra without a presentation by relations.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.DiagonalToric

open ProjectiveToric DiagonalWeights AddMonoidAlgebra

universe u v

variable {I : Type u} [DecidableEq I] {k : Type u} [Field k] {R : Type v} [CommRing R]

local notation "S" => semigroup (weight (I := I))

/-- Remove the contribution of the vertex generator in the chosen coordinate. -/
def tangentOffset (i j a : I) : S →+ ℤ where
  toFun m := m.val.2 a - (degree weight m : ℤ) * weight (i,j) a
  map_zero' := by simp
  map_add' m n := by
    change m.val.2 a + n.val.2 a - (degree weight (m + n) : ℤ) * weight (i,j) a = _
    rw [map_add, Nat.cast_add, add_mul]
    abel

theorem tangentOffset_generator (i j a s t : I) :
    tangentOffset i j a (generator weight (s,t)) = weight (s,t) a - weight (i,j) a := by
  change weight (s,t) a - ((1 : ℕ) : ℤ) * weight (i,j) a = _
  rw [Nat.cast_one, one_mul]

theorem tangentOffset_of_height_zero (i j a : I) (m : S) (h : vertexHeight i j m.val = 0) :
    tangentOffset i j a m = 0 := by
  rw [(vertexHeight_face i j m).2 h, map_nsmul, tangentOffset_generator, sub_self, smul_zero]

variable (φ : k →+* R) (r : R) (hr : r * r = 0)

/-- The height-zero ray specializes to one. At height one retain only
monomials with nonzero offset at a. -/
def tangentFactor (h z : ℤ) : R :=
  if h = 0 then 1 else if h = 1 ∧ z ≠ 0 then r else 0

include hr in
private theorem tangentFactor_mul (m n s t : ℤ) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hs : m = 0 → s = 0) (ht : n = 0 → t = 0) :
    tangentFactor r (m+n) (s+t) = tangentFactor r m s * tangentFactor r n t := by
  by_cases h : m = 0
  · rw [hs h, h, zero_add, zero_add]
    simp [tangentFactor]
  by_cases h' : n = 0
  · rw [ht h', h', add_zero, add_zero]
    simp [tangentFactor]
  have h₀ : m + n ≠ 0 := by omega
  have h₁ : m + n ≠ 1 := by omega
  simp only [tangentFactor, ite_eq_right h₀, h₁, false_and, ite_false,
    ite_eq_right h, ite_eq_right h']
  split_ifs <;> simp [hr]

def vertexTangentMonoid (i j a : I) : Multiplicative S →* R where
  toFun m := tangentFactor r (vertexHeight i j m.toAdd.val) (tangentOffset i j a m.toAdd)
  map_one' := by
    change tangentFactor r (vertexHeight i j 0) (tangentOffset i j a 0) = 1
    simp [tangentFactor]
  map_mul' m n := by
    change tangentFactor r (vertexHeight i j (m.toAdd.val + n.toAdd.val))
      (tangentOffset i j a (m.toAdd + n.toAdd)) = _
    rw [map_add, map_add]
    exact tangentFactor_mul r hr _ _ _ _ (vertexHeight_face i j m.toAdd).1
      (vertexHeight_face i j n.toAdd).1 (tangentOffset_of_height_zero i j a _)
      (tangentOffset_of_height_zero i j a _)

/-- The tangent specialization at i→j in the pair of directions through a. -/
def vertexTangent (i j a : I) : Ring k I →+* R :=
  (AddMonoidAlgebra.lift R R S (vertexTangentMonoid r hr i j a)).toRingHom.comp (mapRingHom S φ)

theorem vertexTangent_single (i j a : I) (m : S) (c : k) :
    vertexTangent φ r hr i j a (single m c) =
      φ c * tangentFactor r (vertexHeight i j m.val) (tangentOffset i j a m) := by
  change AddMonoidAlgebra.lift R R S (vertexTangentMonoid r hr i j a)
    (mapRingHom S φ (single m c)) = _
  rw [mapRingHom_single, lift_single]
  rfl

theorem vertexTangent_zero (i j a : I) (c : k) :
    vertexTangent φ r hr i j a (single 0 c) = φ c := by
  rw [vertexTangent_single]
  change φ c * tangentFactor r (vertexHeight i j 0) (tangentOffset i j a 0) = _
  simp [tangentFactor]

private theorem vertexTangent_formula (i j a s t : I) :
    vertexTangent φ r hr i j a (entry k s t) =
      tangentFactor r (2 + weight (s,t) i - weight (s,t) j) (weight (s,t) a - weight (i,j) a) := by
  rw [entry, coordinate, vertexTangent_single, map_one, one_mul, tangentOffset_generator]
  simp [vertexHeight, generator]

variable {i j a b : I}

theorem vertexTangent_entry (hij : i ≠ j) (a : I) :
    vertexTangent φ r hr i j a (entry k i j) = 1 := by
  rw [vertexTangent_formula]
  simp [tangentFactor, weight, hij, hij.symm]

theorem vertexTangent_left (hij : i ≠ j) (hia : i ≠ a) (hja : j ≠ a) :
    vertexTangent φ r hr i j a (entry k i a) = r := by
  rw [vertexTangent_formula]
  simp [tangentFactor, weight, hij.symm, hia, hia.symm, hja, hja.symm]

theorem vertexTangent_right (hij : i ≠ j) (hia : i ≠ a) (hja : j ≠ a) :
    vertexTangent φ r hr i j a (entry k a j) = r := by
  rw [vertexTangent_formula]
  simp [tangentFactor, weight, hij, hia, hia.symm, hja, hja.symm]

theorem vertexTangent_left_other (hij : i ≠ j) (hia : i ≠ a) (hja : j ≠ a)
    (hib : i ≠ b) (hjb : j ≠ b) (hab : a ≠ b) :
    vertexTangent φ r hr i j a (entry k i b) = 0 := by
  rw [vertexTangent_formula]
  simp [tangentFactor, weight, hij.symm, hia.symm, hja.symm, hib, hjb, hab]

theorem vertexTangent_right_other (hij : i ≠ j) (hia : i ≠ a) (hja : j ≠ a)
    (hib : i ≠ b) (hjb : j ≠ b) (hab : a ≠ b) :
    vertexTangent φ r hr i j a (entry k b j) = 0 := by
  rw [vertexTangent_formula]
  simp [tangentFactor, weight, hij, hia.symm, hja.symm, hib, hjb, hab]

end HodgeConjecture.DiagonalToric
