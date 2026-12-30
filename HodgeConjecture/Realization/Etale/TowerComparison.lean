module

public import HodgeConjecture.Realization.Etale.BigSmall
public import HodgeConjecture.Realization.Etale.SmallRoots
public import HodgeConjecture.Realization.Etale.TateCohomology

/-!
# Comparing the systems with one Tate twist

The comparison uses the small site's own roots-of-unity sheaves and
their power maps. A stagewise inverse gives the inverse on compatible
families, without an exactness assertion about inverse limits.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleAdic.Tower

open CategoryTheory

variable {ℓ : ℕ} [Fact ℓ.Prime] {A B : Tower ℓ}

/-- A levelwise equivalence respecting the steps induces an equivalence on limits. -/
def limitEquiv (e : ∀ n, A.obj n ≃+ B.obj n)
    (h : ∀ n x, e n (A.step n x) = B.step n (e (n + 1) x)) :
    A.limit ≃ₗ[ℤ_[ℓ]] B.limit :=
  let f : ∀ n, A.obj n ⟶ B.obj n := fun n ↦ AddCommGrpCat.ofHom (e n).toAddMonoidHom
  let hf : ∀ n, f (n + 1) ≫ B.step n = A.step n ≫ f n := by
    intro n
    apply ConcreteCategory.hom_ext
    intro x
    exact (h n x).symm
  { Tower.map f hf with
    invFun := fun y ↦ ⟨fun n ↦ (e n).symm (y.val n), fun n ↦ by
      apply (e n).injective
      rw [h, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, y.property]⟩
    left_inv := fun x ↦ Subtype.ext (funext fun n ↦ (e n).symm_apply_apply (x.val n))
    right_inv := fun y ↦ Subtype.ext (funext fun n ↦ (e n).apply_symm_apply (y.val n)) }

end HodgeConjecture.EtaleAdic.Tower

namespace HodgeConjecture.EtaleTate

open AlgebraicGeometry CategoryTheory Opposite EtaleCohomology EtaleAdic
open scoped TensorProduct

attribute [local instance] smallGrothendieck grothendieck

variable (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) (X : Scheme.{0})

/-- Ordinary sheaf cohomology on the small étale site of X. -/
abbrev smallH (n : ℕ) := Sheaf.H.{1} (smallMu ℓ n X) i

/-- Changing an isomorphic coefficient sheaf on the small site. -/
def changeCoefficients {F G : smallSheaf X} (e : F ≅ G) :
    Sheaf.H.{1} F i ≃+ Sheaf.H.{1} G i :=
  { Sheaf.H.map e.hom i with
    invFun := Sheaf.H.map e.inv i
    left_inv := fun x ↦ by
      change Sheaf.H.map e.inv i (Sheaf.H.map e.hom i x) = x
      rw [← Sheaf.H.map_comp_apply, e.hom_inv_id, Sheaf.H.map_id_apply]
    right_inv := fun y ↦ by
      change Sheaf.H.map e.hom i (Sheaf.H.map e.inv i y) = y
      rw [← Sheaf.H.map_comp_apply, e.inv_hom_id, Sheaf.H.map_id_apply] }

/-- Big and small finite-level groups with roots-of-unity coefficients. -/
def stageEquiv (n : ℕ) : (tower ℓ i X).obj n ≃+ smallH ℓ i X n :=
  (bigSmall X (mu ℓ n) i).trans
    (changeCoefficients i X (restrictMuIso ℓ n X))

theorem stageEquiv_step (n : ℕ) (x : (tower ℓ i X).obj (n + 1)) :
    stageEquiv ℓ i X n ((tower ℓ i X).step n x) =
      Sheaf.H.map (smallTransition ℓ n X) i (stageEquiv ℓ i X (n + 1) x) := by
  change Sheaf.H.map (restrictMuIso ℓ n X).hom i
    (bigSmall X _ i (((cohomology i).map (transition ℓ n)).app (op X) x)) =
    Sheaf.H.map (smallTransition ℓ n X) i (Sheaf.H.map (restrictMuIso ℓ (n + 1) X).hom i (bigSmall X _ i x))
  rw [bigSmall_natural, ← Sheaf.H.map_comp_apply, restrictMuIso_natural,
    Sheaf.H.map_comp_apply]

/-- The small-site tower uses the power maps in small-site sheaf cohomology. -/
def smallTower : Tower ℓ where
  obj n := AddCommGrpCat.of (smallH ℓ i X n)
  step n := AddCommGrpCat.ofHom (Sheaf.H.map (smallTransition ℓ n X) i)
  killed n x := by
    obtain ⟨y, rfl⟩ := (stageEquiv ℓ i X n).surjective x
    exact (map_nsmul (stageEquiv ℓ i X n) _ _).symm.trans
      (by rw [(tower ℓ i X).killed n, map_zero])

/-- The comparison on integral cohomology. -/
def integralEquiv : integral ℓ i X ≃ₗ[ℤ_[ℓ]] (smallTower ℓ i X).limit :=
  Tower.limitEquiv (A := tower ℓ i X) (B := smallTower ℓ i X)
    (stageEquiv ℓ i X) (stageEquiv_step ℓ i X)

theorem integralEquiv_apply (x : integral ℓ i X) (n : ℕ) :
    (integralEquiv ℓ i X x).val n = stageEquiv ℓ i X n (x.val n) := rfl

/-- The comparison after extension of scalars to ℚ_[ℓ]. -/
def rationalEquiv : rational ℓ i X ≃ₗ[ℚ_[ℓ]]
    ℚ_[ℓ] ⊗[ℤ_[ℓ]] (smallTower ℓ i X).limit :=
  LinearEquiv.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _ (integralEquiv ℓ i X)

end HodgeConjecture.EtaleTate
