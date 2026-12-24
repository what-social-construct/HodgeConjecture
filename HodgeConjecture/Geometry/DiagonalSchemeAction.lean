module

public import HodgeConjecture.Geometry.TorusMultiplication
public import HodgeConjecture.Geometry.DiagonalToricBoundary
public import HodgeConjecture.Geometry.DiagonalNormality
public import HodgeConjecture.Geometry.DiagonalRelabel

/-!
# The effective torus acts on the normal projective diagonal model

Let L be the sum-zero character lattice, S the homogeneous weight monoid,
D = k[L], T = Spec D and X = Proj k[S]. We use Proj D[S] for T ×ₖ X
and Spec D[L] for T ×ₖ T, with the two pullbacks proved below. In these
coordinates the action is induced by Xᵐ ↦ [weight m] Xᵐ. Its restriction
along the diagonal chart is the multiplication of T.

All maps act on schemes. A choice of label is needed to display the
diagonal chart, while the action and its laws also allow the empty set.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.DiagonalToric

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DiagonalWeights ProjectiveToric MonomialAction

universe u

variable (k : Type u) [Field k] (I : Type u) [DecidableEq I]

abbrev Characters := AddMonoidAlgebra k (Lattice I)
abbrev torus : Scheme.{u} := Spec (.of (Characters k I))

abbrev torusBase : torus k I ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (Characters k I)))

abbrev family : Scheme.{u} := Proj (MonomialAction.grades
  (degree (weight (I := I))) (Characters k I))

abbrev parameter : family k I ⟶ torus k I := toBase (degree weight) (Characters k I)

abbrev projection : family k I ⟶ variety k I :=
  projMap (degree weight) (algebraMap k (Characters k I)) 1

/-- The two maps really exhibit the universal family as T ×ₖ X. -/
theorem family_isPullback :
    IsPullback (parameter k I) (projection k I) (torusBase k I) (structureMap (weight (I := I)) k) :=
  (MonomialAction.isPullback (degree weight) (generator (weight (I := I))) (fun _ ↦ rfl)
    (exists_coordinate weight k) (algebraMap k (Characters k I))).flip

/-- The universal action expressed using the homogeneous coordinate algebra. -/
abbrev universalAction : family k I ⟶ variety k I :=
  actionMap (degree weight) (exponent I) k

theorem universalAction_base :
    universalAction k I ≫ structureMap (weight (I := I)) k = parameter k I ≫ torusBase k I :=
  projMap_toBase (degree weight) _ _

/-- The action with domain the categorical pullback itself. -/
def action : pullback (torusBase k I) (structureMap (weight (I := I)) k) ⟶ variety k I :=
  (family_isPullback k I).isoPullback.inv ≫ universalAction k I

@[reassoc]
theorem family_action :
    (family_isPullback k I).isoPullback.hom ≫ action k I = universalAction k I := by
  rw [action, Iso.hom_inv_id_assoc]

theorem action_base :
    action k I ≫ structureMap (weight (I := I)) k = pullback.fst (torusBase k I) (structureMap (weight (I := I)) k) ≫ torusBase k I := by
  rw [← cancel_epi (family_isPullback k I).isoPullback.hom, family_action_assoc,
    universalAction_base, IsPullback.isoPullback_hom_fst_assoc]

abbrev torusSquare : Scheme.{u} :=
  Spec (.of (AddMonoidAlgebra (Characters k I) (Lattice I)))

abbrev first : torusSquare k I ⟶ torus k I :=
  Spec.map (CommRingCat.ofHom (algebraMap (Characters k I)
    (AddMonoidAlgebra (Characters k I) (Lattice I))))

abbrev second : torusSquare k I ⟶ torus k I :=
  Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom (Lattice I)
    (algebraMap k (Characters k I))))

theorem torusSquare_isPullback :
    IsPullback (first k I) (second k I) (torusBase k I) (torusBase k I) :=
  (characterPullback (Lattice I) (algebraMap k (Characters k I))).flip

abbrev multiply : torusSquare k I ⟶ torus k I :=
  Spec.map (CommRingCat.ofHom (coproduct (Lattice I) k))

abbrev identityPoint : Spec (.of k) ⟶ torus k I :=
  Spec.map (CommRingCat.ofHom (counit (Lattice I) k))

/-- The action morphism at the identity section. -/
theorem action_identity :
    projMap (degree weight) (counit (Lattice I) k) 1 ≫ universalAction k I = 𝟙 _ :=
  unit_law (degree weight) (exponent I) k

/-- The triple product over k is also computed by extending coefficients. -/
theorem triple_isPullback :
    IsPullback
      (toBase (degree (weight (I := I))) (AddMonoidAlgebra (Characters k I) (Lattice I)))
      (projMap (degree weight) (algebraMap (Characters k I)
        (AddMonoidAlgebra (Characters k I) (Lattice I))) 1)
      (first k I) (parameter k I) := by
  refine (MonomialAction.isPullback (degree weight) (generator (weight (I := I)))
    (fun _ ↦ rfl) ?_ _).flip
  intro x
  obtain ⟨p,hp⟩ := exists_coordinate weight k (projection k I x)
  have h : x ∈ projection k I ⁻¹ᵁ Proj.basicOpen (grades k I) (coordinate weight k p) := hp
  rw [projection, coordinate, preimage_monomial] at h
  exact ⟨p,h⟩

/-- The associativity diagram on T ×ₖ T ×ₖ X. -/
theorem action_associative :
    projMap (degree weight) (coproduct (Lattice I) k) 1 ≫ universalAction k I =
      actionMap (degree weight) (exponent I) (Characters k I) ≫ universalAction k I :=
  associativity_law (degree weight) (exponent I) k

/-- Vanishing of every coordinate is preserved as a locus over the torus. -/
theorem action_preimage_entry (i j : I) :
    universalAction k I ⁻¹ᵁ Proj.basicOpen (grades k I) (entry k i j) =
      projection k I ⁻¹ᵁ Proj.basicOpen (grades k I) (entry k i j) :=
  (preimage_monomial (degree weight) (algebraMap k (Characters k I))
    (universal (exponent I) k) (generator weight (i,j))).trans
      (preimage_monomial _ _ 1 _).symm

variable {I}

/-- The map id × j from T ×ₖ T to T ×ₖ X in character coordinates. -/
abbrev chartFamily (b : I) : torusSquare k I ⟶ family k I :=
  MonomialChart.torusMap (degree weight) (exponent I) (generator weight (b,b)) rfl
    (exponent_diagonal b) (Characters k I)

theorem chartFamily_fst (b : I) :
    chartFamily k b ≫ parameter k I = first k I :=
  torusMap_toBase (degree weight) (exponent I) (generator weight (b,b)) rfl
    (exponent_diagonal b) (Characters k I)

variable [Fintype I]

theorem chartFamily_snd (b : I) :
    chartFamily k b ≫ projection k I = second k I ≫ torusInclusion k b :=
  torusMap_baseChange (degree weight) (exponent I) (generator weight (b,b)) rfl
    (exponent_diagonal b) (algebraMap k (Characters k I))

theorem chartFamily_action (b : I) :
    chartFamily k b ≫ universalAction k I = multiply k I ≫ torusInclusion k b :=
  torusMap_actionMap (degree weight) (exponent I) (generator weight (b,b)) rfl
    (exponent_diagonal b) k

/-- Extension of torus multiplication on the actual fiber product. -/
theorem action_restrict (b : I) :
    pullback.lift (first k I) (second k I ≫ torusInclusion k b)
      (show first k I ≫ torusBase k I =
        (second k I ≫ torusInclusion k b) ≫ structureMap (weight (I := I)) k from by
        rw [← chartFamily_fst k b, ← chartFamily_snd k b, Category.assoc,
          (family_isPullback k I).w, Category.assoc]) ≫ action k I =
      multiply k I ≫ torusInclusion k b := by
  rw [← chartFamily_action k b, ← family_action, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, IsPullback.isoPullback_hom_fst, chartFamily_fst]
  · rw [pullback.lift_snd, Category.assoc, IsPullback.isoPullback_hom_snd, chartFamily_snd]

end HodgeConjecture.DiagonalToric

end
