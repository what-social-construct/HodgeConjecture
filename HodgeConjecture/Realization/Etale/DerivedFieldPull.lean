module

public import HodgeConjecture.Realization.Etale.SpaceDescent
public import Mathlib.Algebra.Homology.DerivedCategory.Plus

/-!
# The bounded-below derived groups in field descent

The single complex with ℤ in degree i is ℤ[−i]. A comparison
written with source single(−q) must therefore use q = −i.
The equivalence below is objectwise. Compatibility with a proposed
derived inverse image functor is a separate, explicit hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleRuling

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry
open EtaleCohomology EtaleTate DerivedCategory

attribute [local instance] HasDerivedCategory.standard smallGrothendieck

universe w

/-- Move the shift from the target of Ext to the source, then use fullness of D⁺. -/
def extPlusEquiv {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C]
    (Z F : C) (i : ℕ) :
    Ext.{w} Z F i ≃ ((Plus.singleFunctor C (i : ℤ)).obj Z ⟶
      (Plus.singleFunctor C 0).obj F) := by
  let e := ((shiftEquiv (DerivedCategory C) (i : ℤ)).symm.toAdjunction.homEquiv
    ((singleFunctor C 0).obj Z) ((singleFunctor C 0).obj F)).symm
  let s := ((singleFunctors C).shiftIso (-(i : ℤ)) i 0 (by simp)).app Z
  exact Ext.homEquiv.trans (e.trans (s.homFromEquiv.trans
    ((Functor.FullyFaithful.ofFullyFaithful (Plus.ι (C := C))).homEquiv
      (X := (Plus.singleFunctor C (i : ℤ)).obj Z) (Y := (Plus.singleFunctor C 0).obj F)).symm))

abbrev derivedRoots (X : Scheme.{0}) (ℓ n : ℕ) :=
  (Plus.singleFunctor (smallSheaf X) 0).obj (smallMu ℓ n X)

abbrev derivedZ (X : Scheme.{0}) (i : ℕ) :=
  (Plus.singleFunctor (smallSheaf X) (i : ℤ)).obj (smallZ X)

def smallPlusEquiv (X : Scheme.{0}) (ℓ i n : ℕ) :
    smallH ℓ i X n ≃ (derivedZ X i ⟶ derivedRoots X ℓ n) :=
  extPlusEquiv (smallZ X) (smallMu ℓ n X) i

open Opposite
open ComplexParameter (base)

abbrev rootsHomology (X : Scheme.{0}) (ℓ n : ℕ) (q : ℤ) :=
  (Plus.homologyFunctor (smallSheaf X) q).obj (derivedRoots X ℓ n)

/-- Every section is already killed by the same integer on the whole object. -/
theorem rootsHomology_killed (X : Scheme.{0}) (ℓ n : ℕ) (q : ℤ)
    (U : X.Etale) (x : (rootsHomology X ℓ n q).obj.obj (op U)) : (ℓ ^ n : ℕ) • x = 0 := by
  let L := Plus.singleFunctor (smallSheaf X) 0 ⋙ Plus.homologyFunctor (smallSheaf X) q ⋙
    sheafToPresheaf X.smallEtaleTopology Ab.{1} ⋙ (evaluation _ _).obj (op U)
  have e : (ℓ ^ n : ℕ) • 𝟙 (L.obj (smallMu ℓ n X)) = 0 := by
    rw [← L.map_id, ← Functor.map_nsmul, smallMu_killed, L.map_zero]
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom e) x

/-- The local torsion condition of 0F0B for every homology sheaf of μ in degree zero. -/
theorem rootsHomology_local (X : Scheme.{0}) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (q : ℤ)
    (U : X.Etale) (x : (rootsHomology X ℓ n q).obj.obj (op U)) :
    ∃ S : Sieve U, S ∈ X.smallEtaleTopology U ∧
      ∀ (V : X.Etale) (f : V ⟶ U), S f →
        ∃ m : ℕ, (0 < m ∧ IsUnit (m : Γ(Spec (.of base), ⊤))) ∧
          m • (rootsHomology X ℓ n q).obj.map f.op x = 0 := by
  refine ⟨⊤, X.smallEtaleTopology.top_mem _, fun V f _ ↦
    ⟨ℓ ^ n, ⟨pow_pos (Fact.out : ℓ.Prime).pos n, ?_⟩, rootsHomology_killed X ℓ n q V _⟩⟩
  have e : base →+* Γ(Spec (.of base), ⊤) := (Scheme.ΓSpecIso (.of base)).inv.hom
  have hl : (ℓ : base) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  simpa using (isUnit_iff_ne_zero.mpr (pow_ne_zero n hl)).map e

/-- A surjective derived pullback passes to our finite-level groups once its
square with the site pullback commutes. The codomain of the given pullback
still uses the pulled-back coefficient complex, as in 0F0B. -/
theorem smallPull_surjective_of_derived {Y X : Scheme.{0}} (p : X ⟶ Y)
    (ℓ : ℕ) [Fact ℓ.Prime] (i n : ℕ) (L : Plus (smallSheaf Y) ⥤ Plus (smallSheaf X))
    (eZ : derivedZ X i ≅ L.obj (derivedZ Y i))
    (eF : L.obj (derivedRoots Y ℓ n) ≅ derivedRoots X ℓ n)
    (hs : Function.Surjective (fun a : derivedZ Y i ⟶ derivedRoots Y ℓ n ↦ eZ.hom ≫ L.map a))
    (comm : ∀ a, smallPlusEquiv X ℓ i n (smallPull ℓ i n p a) =
      eZ.hom ≫ L.map (smallPlusEquiv Y ℓ i n a) ≫ eF.hom) :
    Function.Surjective (smallPull ℓ i n p) := by
  intro x
  obtain ⟨a, ha⟩ := hs (smallPlusEquiv X ℓ i n x ≫ eF.inv)
  obtain ⟨b, rfl⟩ := (smallPlusEquiv Y ℓ i n).surjective a
  refine ⟨b, (smallPlusEquiv X ℓ i n).injective ?_⟩
  change eZ.hom ≫ L.map (smallPlusEquiv Y ℓ i n b) = _ at ha
  rw [comm, ← Category.assoc, ha, Category.assoc, eF.inv_hom_id, Category.comp_id]

end HodgeConjecture.EtaleRuling
