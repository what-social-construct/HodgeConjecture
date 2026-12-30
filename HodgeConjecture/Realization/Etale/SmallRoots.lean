module

public import HodgeConjecture.Realization.Etale.SmallSite
public import HodgeConjecture.Realization.Etale.TateTower

/-!
# Finite Tate coefficients on the small étale site

Restriction commutes with sheafification since the forgetful functor is
both continuous and cocontinuous. Naturality identifies every power map
in the restricted tower with its counterpart defined on the small site.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleTate

open AlgebraicGeometry CategoryTheory EtaleCohomology

attribute [local instance] EtaleCohomology.continuous EtaleCohomology.cocontinuous

variable (ℓ n : ℕ) [Fact ℓ.Prime] (X : Scheme.{0})

/-- Restriction of presheaves followed by small-site sheafification. -/
def smallSheafify : (Scheme.{0}ᵒᵖ ⥤ Ab.{1}) ⥤ smallSheaf X :=
  (Functor.whiskeringLeft _ _ Ab.{1}).obj
      (Scheme.Etale.forget X ⋙ Over.forget X).op ⋙
    presheafToSheaf X.smallEtaleTopology Ab.{1}

/-- Restricting a sheafification amounts to sheafifying the restricted presheaf. -/
def restrictSheafifyIso :
    presheafToSheaf Scheme.etaleTopology Ab.{1} ⋙ restrictSmall X ≅ smallSheafify X := by
  have := Functor.isContinuous_comp (Scheme.Etale.forget X) (Over.forget X)
    X.smallEtaleTopology (Scheme.etaleTopology.over X) Scheme.etaleTopology
  have := isCocontinuous_comp (Scheme.Etale.forget X) (Over.forget X)
    X.smallEtaleTopology (Scheme.etaleTopology.over X) (L := Scheme.etaleTopology)
  exact ((Scheme.Etale.forget X ⋙ Over.forget X).pushforwardContinuousSheafificationCompatibility
    Ab.{1} X.smallEtaleTopology Scheme.etaleTopology).symm

/-- Sheafify the presheaf assigning to an étale U over X the ℓⁿ-th roots
of unity in the units of its global sections. -/
def smallMu : smallSheaf X :=
  (smallSheafify X).obj (rootsPresheaf (ℓ ^ n))

/-- The small-site transition is induced by raising roots to the ℓ-th power. -/
def smallTransition : smallMu ℓ (n + 1) X ⟶ smallMu ℓ n X :=
  (smallSheafify X).map (Functor.whiskerLeft Scheme.Γ
    (Functor.whiskerRight (rootsTransition ℓ n) AddCommGrpCat.uliftFunctor.{1}))

/-- The coefficient comparison at a single level. -/
def restrictMuIso : (restrictSmall X).obj (mu ℓ n) ≅ smallMu ℓ n X :=
  (restrictSheafifyIso X).app (rootsPresheaf (ℓ ^ n))

theorem restrictMuIso_natural :
    (restrictSmall X).map (transition ℓ n) ≫ (restrictMuIso ℓ n X).hom =
      (restrictMuIso ℓ (n + 1) X).hom ≫ smallTransition ℓ n X :=
  (restrictSheafifyIso X).hom.naturality (Functor.whiskerLeft Scheme.Γ
    (Functor.whiskerRight (rootsTransition ℓ n) AddCommGrpCat.uliftFunctor.{1}))

omit [Fact ℓ.Prime] in
theorem smallMu_killed : (ℓ ^ n : ℕ) • 𝟙 (smallMu ℓ n X) = 0 := by
  unfold smallMu smallSheafify
  rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, rootsPresheaf_killed, Functor.map_zero]

end HodgeConjecture.EtaleTate
