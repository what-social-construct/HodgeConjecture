module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Extension from a slice by direct sums

Restriction along `Over.forget X` has a left adjoint on abelian presheaves.
At `T` take the coproduct over the possible structure maps `T ⟶ X`.
Each summand is functorial by restriction along a triangle over `X`.
Exactness of coproducts in abelian groups gives preservation of monomorphisms.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleCohomology

open CategoryTheory Limits Opposite

variable {C : Type 1} [Category.{0} C] {X : C}

namespace OverSum

variable (F : (Over X)ᵒᵖ ⥤ Ab.{1})

abbrev family (T : C) (t : T ⟶ X) := F.obj (op (Over.mk t))

/-- Pull back both the indexing map and the section over it. -/
def pull {S T : C} (f : S ⟶ T) : ∐ family F T ⟶ ∐ family F S :=
  Sigma.desc fun t ↦ F.map (Over.homMk (U := Over.mk (f ≫ t)) (V := Over.mk t) f rfl).op ≫
    Sigma.ι (family F S) (f ≫ t)

@[reassoc]
lemma ι_pull {S T : C} (f : S ⟶ T) (t : T ⟶ X) (s : S ⟶ X) (e : f ≫ t = s) :
    Sigma.ι (family F T) t ≫ pull F f =
      F.map (Over.homMk (U := Over.mk s) (V := Over.mk t) f e).op ≫
        Sigma.ι (family F S) s := by
  subst s
  exact Sigma.ι_comp_desc _ _

def presheaf : Cᵒᵖ ⥤ Ab.{1} where
  obj T := ∐ family F T.unop
  map f := pull F f.unop
  map_id T := by
    apply Sigma.hom_ext
    intro t
    rw [unop_id, ι_pull F _ t t (Category.id_comp t)]
    change F.map (𝟙 _) ≫ _ = _
    rw [F.map_id, Category.id_comp, Category.comp_id]
  map_comp {T S R} f g := by
    apply Sigma.hom_ext
    intro t
    rw [unop_comp, ι_pull F _ t (g.unop ≫ f.unop ≫ t) (Category.assoc _ _ _),
      ι_pull_assoc F f.unop t _ rfl, ι_pull F g.unop _ _ rfl,
      ← Category.assoc (F.map _) (F.map _) _, ← F.map_comp]
    rfl

end OverSum

open OverSum

/-- Left adjoint on presheaves to restriction to the slice at `X`. -/
def overSum (X : C) : ((Over X)ᵒᵖ ⥤ Ab.{1}) ⥤ (Cᵒᵖ ⥤ Ab.{1}) where
  obj := presheaf
  map {F G} a :=
    { app := fun T ↦ Limits.Sigma.map (g := family F T.unop) (f := family G T.unop)
        (fun t ↦ a.app (op (Over.mk t)))
      naturality := by
        intro T S f
        apply Sigma.hom_ext
        intro t
        dsimp only [presheaf]
        rw [ι_pull_assoc F f.unop t _ rfl, Sigma.ι_map_assoc, Sigma.ι_map,
          ι_pull G f.unop t _ rfl, a.naturality_assoc] }
  map_id F := by
    ext T : 2
    exact Limits.Sigma.map_id (f := family F T.unop)
  map_comp a b := by
    ext T : 2
    apply Sigma.hom_ext
    intro t
    dsimp only [NatTrans.comp_app]
    rw [Sigma.ι_map, Sigma.ι_map_assoc, Sigma.ι_map, Category.assoc]

private lemma mono_coproduct {I : Type} {A B : I → Ab.{1}} (m : ∀ i, A i ⟶ B i)
    [∀ i, Mono (m i)] : Mono (Limits.Sigma.map m) := by
  let φ : Discrete.functor A ⟶ Discrete.functor B := Discrete.natTrans fun i ↦ m i.as
  have : Mono φ := (NatTrans.mono_iff_mono_app φ).2 fun i ↦ inferInstanceAs (Mono (m i.as))
  have : AB4OfSize.{0} Ab.{1} := AB4OfSize_shrink.{0, 1} Ab.{1}
  exact (colim (J := Discrete I) (C := Ab.{1})).map_mono φ

instance overSum_preservesMonomorphisms (X : C) : (overSum X).PreservesMonomorphisms where
  preserves {F G} a _ := by
    rw [NatTrans.mono_iff_mono_app]
    intro T
    exact mono_coproduct (A := family F T.unop) (B := family G T.unop)
      (fun t ↦ a.app (op (Over.mk t)))

namespace OverSum

variable (F : (Over X)ᵒᵖ ⥤ Ab.{1}) (G : Cᵒᵖ ⥤ Ab.{1})

/-- Restrict a map out of the coproduct to each of its summands. -/
def homEquiv : ((overSum X).obj F ⟶ G) ≃ (F ⟶ (Over.forget X).op ⋙ G) where
  toFun a :=
    { app := fun T ↦ Sigma.ι (family F T.unop.left) T.unop.hom ≫ a.app (op T.unop.left)
      naturality := by
        intro T S f
        dsimp only [Functor.comp_map, Functor.op_map, Over.forget_map]
        erw [← Category.assoc, ← ι_pull F f.unop.left T.unop.hom S.unop.hom (Over.w f.unop),
          Category.assoc, Category.assoc]
        exact congrArg (Sigma.ι (family F T.unop.left) T.unop.hom ≫ ·)
          (a.naturality f.unop.left.op) }
  invFun b :=
    { app := fun T ↦ Sigma.desc (f := family F T.unop) (fun t ↦ b.app (op (Over.mk t)))
      naturality := by
        intro T S f
        apply Sigma.hom_ext
        intro t
        dsimp only [overSum, presheaf]
        rw [ι_pull_assoc F f.unop t _ rfl, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc]
        exact b.naturality (Over.homMk (U := Over.mk (f.unop ≫ t)) (V := Over.mk t)
          f.unop rfl).op }
  left_inv a := by
    ext T : 2
    apply Sigma.hom_ext
    intro t
    rw [Sigma.ι_comp_desc]
    rfl
  right_inv b := by
    ext T : 2
    exact Sigma.ι_comp_desc _ _

end OverSum

/-- Extension by direct sums is left adjoint to restriction to the slice. -/
def overSumAdj (X : C) : overSum X ⊣
    (Functor.whiskeringLeft _ _ _).obj (Over.forget X).op := by
  refine Adjunction.mkOfHomEquiv
    { homEquiv := OverSum.homEquiv
      homEquiv_naturality_left_symm := ?_
      homEquiv_naturality_right := ?_ }
  · intro F' F G f g
    ext T : 2
    apply Sigma.hom_ext
    intro t
    dsimp only [homEquiv, Equiv.coe_fn_symm_mk, NatTrans.comp_app, overSum]
    rw [Sigma.ι_comp_desc, Sigma.ι_map_assoc, Sigma.ι_comp_desc]
  · intro F G G' f g
    ext T : 2
    exact (Category.assoc _ _ _).symm

end HodgeConjecture.EtaleCohomology
