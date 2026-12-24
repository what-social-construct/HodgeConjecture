module

public import HodgeConjecture.Geometry.DiagonalSchemeAction

/-!
# The diagonal torus action on arbitrary test schemes

The projection to the base, the identity law and the product law are
verified on maps out of every scheme Y. The maps out of Y need only
agree over the base. This formulation does not require reducedness or
an abundance of rational points.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.MonomialAction

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra

universe u

variable {M L : Type u} [AddCommMonoid M] [AddCommGroup L]
    (d : M →+ ℕ) (w : M →+ L) {R S U : Type u} [CommRing R] [CommRing S] [CommRing U]

theorem projMap_forget (f : R →+* S) (g : S →+* U) (ψ : Multiplicative M →* Uˣ) :
    projMap d g ψ ≫ projMap d f 1 = projMap d (g.comp f) ψ := by
  rw [projMap_comp]
  have h : transport g (1 : Multiplicative M →* Sˣ) = 1 := by
    apply MonoidHom.ext
    intro m
    apply Units.ext
    exact map_one g
  rw [h, one_mul ψ]

variable (R)

theorem forget_identity :
    projMap d (counit L R) 1 ≫ projMap d (algebraMap R (AddMonoidAlgebra R L)) 1 = 𝟙 _ := by
  have h : (counit L R).comp (algebraMap R (AddMonoidAlgebra R L)) = RingHom.id R :=
    RingHom.ext fun r ↦ counit_single L R 0 r
  rw [projMap_forget, h, projMap_id]

theorem forget_product :
    projMap d (coproduct L R) 1 ≫ projMap d (algebraMap R (AddMonoidAlgebra R L)) 1 =
      projMap d (algebraMap (AddMonoidAlgebra R L) (AddMonoidAlgebra (AddMonoidAlgebra R L) L)) 1 ≫
        projMap d (algebraMap R (AddMonoidAlgebra R L)) 1 := by
  rw [projMap_forget, projMap_forget]
  congr 1
  exact RingHom.ext fun r ↦ coproduct_single L R 0 r

/-- Acting on the second factor and forgetting the first parameter
is the same as first forgetting that parameter and then acting. -/
theorem forget_outer_action :
    actionMap d w (AddMonoidAlgebra R L) ≫ projMap d (algebraMap R (AddMonoidAlgebra R L)) 1 =
      projMap d (mapRingHom L (algebraMap R (AddMonoidAlgebra R L))) 1 ≫ actionMap d w R := by
  rw [universal_specialization, actionMap, projMap_forget]
  congr 1
  · apply RingHom.ext
    intro r
    exact (mapRingHom_single (algebraMap R (AddMonoidAlgebra R L)) (0 : L) r).symm
  · apply MonoidHom.ext
    intro m
    apply Units.ext
    change single _ (1 : AddMonoidAlgebra R L) =
      mapRingHom L (algebraMap R (AddMonoidAlgebra R L)) (single (w m.toAdd) 1)
    rw [mapRingHom_single, map_one]
    rfl

theorem forget_outer_product :
    projMap d (mapRingHom L (algebraMap R (AddMonoidAlgebra R L))) 1 ≫
        projMap d (algebraMap R (AddMonoidAlgebra R L)) 1 =
      projMap d (algebraMap (AddMonoidAlgebra R L) (AddMonoidAlgebra (AddMonoidAlgebra R L) L)) 1 ≫
        projMap d (algebraMap R (AddMonoidAlgebra R L)) 1 := by
  rw [projMap_forget, projMap_forget]
  congr 1
  exact RingHom.ext fun r ↦ mapRingHom_single (algebraMap R (AddMonoidAlgebra R L)) (0 : L) r

end HodgeConjecture.MonomialAction

namespace HodgeConjecture.DiagonalToric

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DiagonalWeights ProjectiveToric MonomialAction

universe u

variable {k : Type u} [Field k] {I : Type u} [DecidableEq I] {Y : Scheme.{u}}

local notation "πX" => structureMap (weight (I := I)) k
local notation "πT" => torusBase k I

/-- Apply the actual fiber-product action to two maps over the same base. -/
def actOn (t : Y ⟶ torus k I) (x : Y ⟶ variety k I) (h : t ≫ πT = x ≫ πX) :
    Y ⟶ variety k I :=
  pullback.lift t x h ≫ action k I

theorem actOn_base (t : Y ⟶ torus k I) (x : Y ⟶ variety k I) (h : t ≫ πT = x ≫ πX) :
    actOn t x h ≫ πX = x ≫ πX := by
  rw [actOn, Category.assoc, action_base, pullback.lift_fst_assoc, h]

theorem actOn_eq (t : Y ⟶ torus k I) (x : Y ⟶ variety k I) (h : t ≫ πT = x ≫ πX)
    (y : Y ⟶ family k I) (ht : y ≫ parameter k I = t) (hx : y ≫ projection k I = x) :
    actOn t x h = y ≫ universalAction k I := by
  rw [actOn, ← family_action, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, IsPullback.isoPullback_hom_fst, ht]
  · rw [pullback.lift_snd, Category.assoc, IsPullback.isoPullback_hom_snd, hx]

theorem identityPoint_base (k : Type u) [Field k] (I : Type u) [DecidableEq I] :
    identityPoint k I ≫ torusBase k I = 𝟙 _ := by
  rw [identityPoint, torusBase, ← Spec.map_comp]
  have h : CommRingCat.ofHom (algebraMap k (Characters k I)) ≫
      CommRingCat.ofHom (counit (Lattice I) k) = 𝟙 _ := by
    apply CommRingCat.hom_ext
    exact RingHom.ext fun r ↦ counit_single _ _ 0 r
  rw [h, Spec.map_id]

/-- Acting by the identity section fixes every test point. -/
theorem actOn_identity (x : Y ⟶ variety k I) :
    actOn (x ≫ πX ≫ identityPoint k I) x (by rw [Category.assoc, Category.assoc,
      identityPoint_base, Category.comp_id]) = x := by
  let e := projMap (degree (weight (I := I))) (counit (Lattice I) k) 1
  refine (actOn_eq _ _ _ (x ≫ e) ?_ ?_).trans ?_
  · rw [Category.assoc]
    exact congrArg (x ≫ ·) (projMap_toBase _ _ _)
  · rw [Category.assoc, show e ≫ projection k I = 𝟙 _ from forget_identity _ _]
    exact Category.comp_id x
  · rw [Category.assoc, show e ≫ universalAction k I = 𝟙 _ from action_identity k I]
    exact Category.comp_id x

theorem multiply_base (k : Type u) [Field k] (I : Type u) [DecidableEq I] :
    multiply k I ≫ torusBase k I = first k I ≫ torusBase k I := by
  rw [multiply, first, torusBase, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext fun r ↦ coproduct_single _ _ 0 r

/-- The product of two torus parameters acts by their successive actions.
Here p represents an arbitrary pair over the same base, by torusSquare_isPullback. -/
theorem actOn_product (p : Y ⟶ torusSquare k I) (x : Y ⟶ variety k I)
    (h : p ≫ first k I ≫ πT = x ≫ πX) :
    actOn (p ≫ multiply k I) x (by rw [Category.assoc, multiply_base, h]) =
      actOn (p ≫ first k I)
        (actOn (p ≫ second k I) x (by rw [Category.assoc, ← (torusSquare_isPullback k I).w, h]))
        (by rw [Category.assoc, actOn_base, h]) := by
  let y := (family_isPullback k I).lift (p ≫ first k I) x ((Category.assoc ..).trans h)
  have hy : y ≫ parameter k I = p ≫ first k I := IsPullback.lift_fst ..
  have hx : y ≫ projection k I = x := IsPullback.lift_snd ..
  let z := (triple_isPullback k I).lift p y hy.symm
  let D := Characters k I
  let B := AddMonoidAlgebra D (Lattice I)
  let d := degree (weight (I := I))
  let a := projMap d (algebraMap D B) 1
  let b := projMap d (AddMonoidAlgebra.mapRingHom (Lattice I) (algebraMap k D)) 1
  let c := projMap d (coproduct (Lattice I) k) 1
  let u := actionMap d (exponent I) D
  have hp : z ≫ toBase d B = p := IsPullback.lift_fst ..
  have ha : z ≫ a = y := IsPullback.lift_snd ..
  have hax : z ≫ a ≫ projection k I = x := by rw [← Category.assoc, ha, hx]
  have hc : c ≫ projection k I = a ≫ projection k I := forget_product d k
  have hb : b ≫ projection k I = a ≫ projection k I := forget_outer_product d k
  have hu : u ≫ projection k I = b ≫ universalAction k I :=
    forget_outer_action d (exponent I) k
  have hu₁ : u ≫ parameter k I = toBase d B ≫ first k I := projMap_toBase _ _ _
  have hb₁ : b ≫ parameter k I = toBase d B ≫ second k I := projMap_toBase _ _ _
  have hc₁ : c ≫ parameter k I = toBase d B ≫ multiply k I := projMap_toBase _ _ _
  have hc₂ : (z ≫ c) ≫ projection k I = x := by rw [Category.assoc, hc, hax]
  have hb₂ : (z ≫ b) ≫ projection k I = x := by rw [Category.assoc, hb, hax]
  have hi : (z ≫ b) ≫ parameter k I = p ≫ second k I := by
    rw [Category.assoc, hb₁, ← Category.assoc, hp]
  have hj : (z ≫ c) ≫ parameter k I = p ≫ multiply k I := by
    rw [Category.assoc, hc₁, ← Category.assoc, hp]
  have ht : (z ≫ u) ≫ parameter k I = p ≫ first k I := by
    rw [Category.assoc, hu₁, ← Category.assoc, hp]
  refine (actOn_eq _ _ _ _ hj hc₂).trans ?_
  refine Eq.trans ?_ (actOn_eq _ _ _ _ ht ?_).symm
  · exact (Category.assoc ..).trans
      ((congrArg (z ≫ ·) (action_associative k I)).trans (Category.assoc ..).symm)
  · rw [Category.assoc, hu, ← Category.assoc]
    exact (actOn_eq _ _ _ _ hi hb₂).symm

end HodgeConjecture.DiagonalToric

end
