module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Tate twist at finite levels on the big étale site

At level n the coefficients are the étale sheafification of the
ℓⁿ-th roots of unity in the units of the ring of global sections.
The transition maps send each root to its ℓ-th power.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleTate

open AlgebraicGeometry CategoryTheory

/-- The additive notation for roots of unity is only used to form abelian sheaves. -/
def roots (m : ℕ) : CommRingCat.{0} ⥤ Ab.{0} where
  obj R := AddCommGrpCat.of (Additive (rootsOfUnity m R))
  map f := AddCommGrpCat.ofHom (restrictRootsOfUnity f.hom m).toAdditive
  map_id _ := by rfl
  map_comp _ _ := by rfl

/-- The homomorphism on roots induced by the ℓ-th power map. -/
def rootPower (ℓ n : ℕ) (R : CommRingCat.{0}) :
    rootsOfUnity (ℓ ^ (n + 1)) R →* rootsOfUnity (ℓ ^ n) R where
  toFun z := ⟨z.val ^ ℓ, by
    rw [mem_rootsOfUnity, ← pow_mul, mul_comm ℓ, ← pow_succ]
    exact z.property⟩
  map_one' := Subtype.ext (one_pow _)
  map_mul' z w := Subtype.ext (mul_pow z.val w.val ℓ)

/-- The root power maps commute with change of ring. -/
def rootsTransition (ℓ n : ℕ) : roots (ℓ ^ (n + 1)) ⟶ roots (ℓ ^ n) where
  app R := AddCommGrpCat.ofHom (rootPower ℓ n R).toAdditive
  naturality {R S} f := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Additive.toMul.injective
    apply Subtype.ext
    exact (map_pow (Units.map f.hom.toMonoidHom) z.toMul.val ℓ).symm

/-- Before sheafification, sections over U are m-th roots of unity in Γ(U, ⊤). -/
def rootsPresheaf (m : ℕ) : Scheme.{0}ᵒᵖ ⥤ Ab.{1} :=
  Scheme.Γ ⋙ roots m ⋙ AddCommGrpCat.uliftFunctor.{1}

theorem rootsPresheaf_killed (m : ℕ) : m • 𝟙 (rootsPresheaf m) = 0 := by
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro z
  apply ULift.ext
  let y : Additive (rootsOfUnity m (Scheme.Γ.obj U)) := z.down
  change m • y = 0
  apply Additive.toMul.injective
  rw [toMul_nsmul, toMul_zero]
  exact Subtype.ext y.toMul.property

/-- The étale sheaf μ_{ℓ^n}. -/
def mu (ℓ n : ℕ) [Fact ℓ.Prime] : Sheaf Scheme.etaleTopology.{0} Ab.{1} :=
  (presheafToSheaf _ _).obj (rootsPresheaf (ℓ ^ n))

/-- The canonical maps in the tower of finite Tate coefficients. -/
def transition (ℓ n : ℕ) [Fact ℓ.Prime] : mu ℓ (n + 1) ⟶ mu ℓ n :=
  (presheafToSheaf _ _).map
    (Functor.whiskerLeft Scheme.Γ
      (Functor.whiskerRight (rootsTransition ℓ n) AddCommGrpCat.uliftFunctor.{1}))

theorem mu_killed (ℓ n : ℕ) [Fact ℓ.Prime] : (ℓ ^ n : ℕ) • 𝟙 (mu ℓ n) = 0 := by
  unfold mu
  rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, rootsPresheaf_killed, Functor.map_zero]

end HodgeConjecture.EtaleTate
