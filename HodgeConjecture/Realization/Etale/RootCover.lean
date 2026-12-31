module

public import HodgeConjecture.Realization.Etale.SmallRoots
public import HodgeConjecture.Realization.Etale.RootGerm
public import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable

/-!
# Roots of unity form a constant sheaf

Over an algebraically closed field of characteristic zero the constant
presheaf of roots maps locally bijectively to the roots presheaf. We
check both covering sieves pointwise, including on the empty scheme.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleCohomology

open AlgebraicGeometry CategoryTheory Opposite EtaleTate

variable {k : Type} [Field k] {X : Scheme.{0}} (a : X ⟶ Spec (.of k))

/-- Send a root in the ground field to its pullback on each étale object. -/
def rootConstants (m : ℕ) :
    (Functor.const X.Etaleᵒᵖ).obj ((rootsPresheaf m).obj (op (Spec (.of k)))) ⟶
      (Scheme.Etale.forget X ⋙ Over.forget X).op ⋙ rootsPresheaf m where
  app U := (rootsPresheaf m).map (U.unop.hom ≫ a).op
  naturality {U V} f := by
    change 𝟙 _ ≫ (rootsPresheaf m).map (V.unop.hom ≫ a).op =
      (rootsPresheaf m).map (U.unop.hom ≫ a).op ≫ (rootsPresheaf m).map f.unop.left.op
    rw [Category.id_comp, ← Functor.map_comp, ← op_comp, ← Category.assoc,
      MorphismProperty.Over.w]

private theorem cover_of_pointwise {U : X.Etale} (S : Sieve U)
    (h : ∀ u : U.left, ∃ (V : X.Etale) (f : V ⟶ U), u ∈ Set.range f.left ∧ S f) :
    S ∈ X.smallEtaleTopology U := by
  choose V f hu hf using h
  have hc : Sieve.ofArrows V f ∈ X.smallEtaleTopology U := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    exact Set.eq_univ_of_forall (fun u ↦ Set.mem_iUnion.mpr ⟨u, hu u⟩)
  refine X.smallEtaleTopology.superset_covering ?_ hc
  rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  exact hf

/-- On the small étale site, sheafification identifies the constant roots
with the sheaf of roots. -/
theorem rootConstants_isIso {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{0}} (a : X ⟶ Spec (.of k)) {m : ℕ} (hm : 0 < m) :
    IsIso ((presheafToSheaf X.smallEtaleTopology Ab.{1}).map (rootConstants a m)) := by
  rw [← Sheaf.isLocallyBijective_iff_isIso (A := Ab.{1}),
    Presheaf.isLocallyInjective_presheafToSheaf_map_iff X.smallEtaleTopology (rootConstants a m),
    Presheaf.isLocallySurjective_presheafToSheaf_map_iff X.smallEtaleTopology (rootConstants a m)]
  constructor
  · constructor
    intro U x y hxy
    apply cover_of_pointwise
    intro u
    have : Nonempty U.unop.left := ⟨u⟩
    have he : x = y := root_injective (U := U.unop.left) (U.unop.hom ≫ a) m hxy
    subst y
    exact ⟨U.unop, 𝟙 _, ⟨u, rfl⟩, rfl⟩
  · constructor
    intro U x
    apply cover_of_pointwise
    intro u
    obtain ⟨V, hu, c, hc⟩ := root_neighborhood (U.hom ≫ a) hm x u
    have : Etale U.hom := U.prop
    let W : X.Etale := .mk (V.ι ≫ U.hom)
    refine ⟨W, MorphismProperty.Over.homMk V.ι rfl, ⟨⟨u, hu⟩, rfl⟩, c, ?_⟩
    change (rootsPresheaf m).map ((V.ι ≫ U.hom) ≫ a).op c =
      (rootsPresheaf m).map V.ι.op x
    rwa [Category.assoc]

end HodgeConjecture.EtaleCohomology
