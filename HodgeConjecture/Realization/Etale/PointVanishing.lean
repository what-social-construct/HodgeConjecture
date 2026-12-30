module

public import HodgeConjecture.Realization.Etale.BigCohomology
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Sites.EpiMono

/-!
# Positive-degree étale cohomology of a separably closed point

The identity of Spec Ω lifts through an arrow of every covering sieve.
Epis of abelian sheaves are thus surjective on sections at this point,
so its free abelian sheaf is projective.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleCohomology

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Opposite

/-- Maps out of the free abelian sheaf represent sections over X. -/
def freeSections (X : Scheme.{0}) (F : SiteSheaf) :
    (free.obj X ⟶ F) ≃ F.obj.obj (op X) :=
  (((AddCommGrpCat.adj.whiskerRight Scheme.{0}ᵒᵖ).comp
    (sheafificationAdjunction Scheme.etaleTopology Ab.{1})).homEquiv
      (uliftYoneda.{1}.obj X) F).trans uliftYonedaEquiv.{1}

theorem freeSections_comp {X : Scheme.{0}} {F G : SiteSheaf}
    (f : free.obj X ⟶ F) (g : F ⟶ G) :
    freeSections X G (f ≫ g) = g.hom.app _ (freeSections X F f) := by
  erw [freeSections, Equiv.trans_apply, Adjunction.homEquiv_naturality_right]

variable (Ω : Type) [Field Ω] [IsSepClosed Ω]

/-- Every covering sieve of Spec Ω contains its identity. -/
theorem point_cover_id (R : Sieve (Spec (.of Ω))) (hR : R ∈ Scheme.etaleTopology _) :
    R (𝟙 _) := by
  obtain ⟨Y, f, hf, s, hs⟩ :=
    (Scheme.geometricFiber Ω).jointly_surjective R hR (𝟙 (Spec (.of Ω)))
  change s ≫ f = 𝟙 _ at hs
  rw [← hs]
  exact R.downward_closed hf s

/-- Evaluation at a separably closed point carries epis to surjections. -/
theorem point_surjective {F G : SiteSheaf} (g : F ⟶ G) [Epi g] :
    Function.Surjective (g.hom.app (op (Spec (.of Ω)))) := by
  intro y
  have hs : Sheaf.IsLocallySurjective g :=
    (Sheaf.isLocallySurjective_iff_epi' Ab.{1} g).mpr inferInstance
  have : Presheaf.IsLocallySurjective Scheme.etaleTopology g.hom := hs
  have hm := Presheaf.imageSieve_mem Scheme.etaleTopology g.hom (U := op (Spec (.of Ω))) y
  obtain ⟨x, hx⟩ := point_cover_id Ω _ hm
  refine ⟨x, ?_⟩
  erw [op_id, G.obj.map_id, AddCommGrpCat.id_apply] at hx
  exact hx

theorem point_projective : Projective (free.obj (Spec (.of Ω))) where
  factors {F G} f g _ := by
    obtain ⟨x, hx⟩ := point_surjective Ω g (freeSections _ _ f)
    refine ⟨(freeSections _ _).symm x, (freeSections _ _).injective ?_⟩
    rw [freeSections_comp, Equiv.apply_symm_apply, hx]

attribute [local instance] grothendieck

/-- All positive-degree big étale cohomology groups vanish at Spec Ω. -/
theorem point_subsingleton (F : SiteSheaf) (n : ℕ) :
    Subsingleton (H F (n + 1) (Spec (.of Ω))) := by
  have := point_projective Ω
  exact Ext.subsingleton_of_projective.{1} (free.obj (Spec (.of Ω))) F n

end HodgeConjecture.EtaleCohomology
