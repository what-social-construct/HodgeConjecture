module

public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Singular cohomology of the complex plane with finite coefficients

Use singular chains valued in the opposite of abelian groups. Its
coproduct in degree n is the product of copies of the coefficient
group indexed by singular n-simplices after passing back to Ab.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.SingularAb

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology

/-- Taking the opposite turns the alternating face maps into the cochain
differentials, with coefficients in an arbitrary abelian group. -/
abbrev cohomology (A : Ab.{0}) (X : TopCat.{0}) (n : ℕ) : Ab.{0} :=
  unop (((singularHomologyFunctor Ab.{0}ᵒᵖ n).obj (op A)).obj X)

theorem contractible (A : Ab.{0}) (X : Type) [TopologicalSpace X] [ContractibleSpace X]
    (n : ℕ) (hn : n ≠ 0) : Subsingleton (cohomology A (TopCat.of X) n) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  let F : TopCat.{0} ⥤ Ab.{0}ᵒᵖ := (singularHomologyFunctor Ab.{0}ᵒᵖ n).obj (op A)
  have h₀ : IsZero (F.obj (TopCat.of Unit)) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ n (op A) _ hn
  have he : F.map (TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun) =
      F.map (𝟙 (TopCat.of X)) := by
    obtain ⟨h⟩ := e.left_inv
    have ht : TopCat.Homotopy (TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun)
        (𝟙 (TopCat.of X)) := h
    exact ht.congr_homologyMap_singularChainComplexFunctor (op A) n
  have hx : IsZero (F.obj (TopCat.of X)) := by
    rw [IsZero.iff_id_eq_zero, ← F.map_id, ← he, F.map_comp,
      h₀.eq_of_tgt (F.map (TopCat.ofHom e.toFun)) 0, zero_comp]
  exact AddCommGrpCat.isZero_iff_subsingleton.mp hx.unop

abbrev planeH2 (ℓ : ℕ) : Ab.{0} :=
  cohomology (AddCommGrpCat.of (ZMod ℓ)) (TopCat.of (ℂ × ℂ)) 2

theorem planeH2_subsingleton (ℓ : ℕ) : Subsingleton (planeH2 ℓ) :=
  contractible _ (ℂ × ℂ) 2 (by decide)

end HodgeConjecture.SingularAb
