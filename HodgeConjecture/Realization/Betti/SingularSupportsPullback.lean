module

public import HodgeConjecture.Realization.Betti.SingularSupports

@[expose] public section

/-!
# Original supported pullback and actual fiberwise assembly

A continuous map with `f⁻¹(G) ⊆ F` maps the complement of `F` into the
complement of `G`. Original relative precomposition therefore gives a
supported pullback, in every degree. Its extension, forgetting and assembly
formulas follow on the same actual cochain representatives. No cohomology
coordinate or local multiplicity defines any map here.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.SingularSupportsPullback

open CategoryTheory HomologicalComplex Opposite Simplicial
open scoped BigOperators

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem complementCondition (f : SingularSupports.space X ⟶ SingularSupports.space Y)
    {F : Set X} {G : Set Y} (h : f ⁻¹' G ⊆ F) : Set.MapsTo f Fᶜ Gᶜ := by
  intro x hx hfx
  exact hx (h hfx)

/-- The support preimage condition induces the original actual simplicial pair condition. -/
theorem pairCondition (f : SingularSupports.space X ⟶ SingularSupports.space Y)
    {F : Set X} {G : Set Y} (h : f ⁻¹' G ⊆ F) :
    SingularSupports.boundary X F ≤
      (SingularSupports.boundary Y G).preimage (TopCat.toSSet.map f) :=
  RelativeCochains.subsetCondition f Fᶜ Gᶜ (complementCondition f h)

/-- Original relative cochain pullback along the supplied continuous map. -/
def pullbackComplex (f : SingularSupports.space X ⟶ SingularSupports.space Y)
    {F : Set X} {G : Set Y} (h : f ⁻¹' G ⊆ F) :
    RelativeCochains.complex (SingularSupports.boundary Y G) ⟶
      RelativeCochains.complex (SingularSupports.boundary X F) :=
  RelativeCochains.pullback (TopCat.toSSet.map f) (pairCondition f h)

@[simp]
theorem pullbackComplex_val (f : SingularSupports.space X ⟶ SingularSupports.space Y)
    {F : Set X} {G : Set Y} (h : f ⁻¹' G ⊆ F) (n : ℕ)
    (φ : RelativeCochains.Cochain (SingularSupports.boundary Y G) n)
    (σ : (SingularSupports.singular X).obj (op ⦋n⦌)) :
    ((pullbackComplex f h).f n φ).val σ =
      φ.val ((TopCat.toSSet.map f).app (op ⦋n⦌) σ) := rfl

/-- Native supported cohomology map induced by that same relative cochain pullback. -/
def pullback (f : SingularSupports.space X ⟶ SingularSupports.space Y)
    {F : Set X} {G : Set Y} (h : f ⁻¹' G ⊆ F) (n : ℕ) :
    SingularSupports.Supported Y G n →ₗ[ℚ] SingularSupports.Supported X F n :=
  (homologyMap (pullbackComplex f h) n).hom

theorem pullbackComplex_congr
    {f g : SingularSupports.space X ⟶ SingularSupports.space Y} (hfg : f = g)
    {F : Set X} {G : Set Y} (hf : f ⁻¹' G ⊆ F) (hg : g ⁻¹' G ⊆ F) :
    pullbackComplex f hf = pullbackComplex g hg := by
  cases hfg
  rfl

theorem pullback_congr
    {f g : SingularSupports.space X ⟶ SingularSupports.space Y} (hfg : f = g)
    {F : Set X} {G : Set Y} (hf : f ⁻¹' G ⊆ F) (hg : g ⁻¹' G ⊆ F) (n : ℕ) :
    pullback f hf n = pullback g hg n := by
  cases hfg
  rfl

theorem compCondition
    {f : SingularSupports.space X ⟶ SingularSupports.space Y}
    {g : SingularSupports.space Y ⟶ SingularSupports.space Z}
    {F : Set X} {G : Set Y} {H : Set Z}
    (hf : f ⁻¹' G ⊆ F) (hg : g ⁻¹' H ⊆ G) : (f ≫ g) ⁻¹' H ⊆ F := by
  intro x hx
  exact hf (hg hx)

theorem pullbackComplex_comp
    (f : SingularSupports.space X ⟶ SingularSupports.space Y)
    (g : SingularSupports.space Y ⟶ SingularSupports.space Z)
    {F : Set X} {G : Set Y} {H : Set Z}
    (hf : f ⁻¹' G ⊆ F) (hg : g ⁻¹' H ⊆ G) :
    pullbackComplex (f ≫ g) (compCondition hf hg) =
      pullbackComplex g hg ≫ pullbackComplex f hf := by
  exact (RelativeCochains.pullback_congr (TopCat.toSSet.map_comp f g)
    (pairCondition (f ≫ g) (compCondition hf hg))
    (RelativeCochains.pairCondition_comp (pairCondition f hf) (pairCondition g hg))).trans
      (RelativeCochains.pullback_comp (TopCat.toSSet.map f) (TopCat.toSSet.map g)
        (pairCondition f hf) (pairCondition g hg))

theorem pullback_comp
    (f : SingularSupports.space X ⟶ SingularSupports.space Y)
    (g : SingularSupports.space Y ⟶ SingularSupports.space Z)
    {F : Set X} {G : Set Y} {H : Set Z}
    (hf : f ⁻¹' G ⊆ F) (hg : g ⁻¹' H ⊆ G) (n : ℕ) :
    pullback (f ≫ g) (compCondition hf hg) n =
      (pullback f hf n).comp (pullback g hg n) := by
  unfold pullback
  rw [pullbackComplex_comp f g hf hg, homologyMap_comp]
  rfl

@[simp]
theorem pullbackComplex_id (F : Set X) :
    pullbackComplex (𝟙 (SingularSupports.space X)) (Set.Subset.rfl :
      (𝟙 (SingularSupports.space X)) ⁻¹' F ⊆ F) = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  funext σ
  change φ.val ((TopCat.toSSet.map (𝟙 (SingularSupports.space X))).app (op ⦋n⦌) σ) = φ.val σ
  rw [TopCat.toSSet.map_id]
  rfl

@[simp]
theorem pullback_id (F : Set X) (n : ℕ) :
    pullback (𝟙 (SingularSupports.space X)) (Set.Subset.rfl :
      (𝟙 (SingularSupports.space X)) ⁻¹' F ⊆ F) n = LinearMap.id := by
  unfold pullback
  rw [pullbackComplex_id, homologyMap_id]
  rfl

/-- Equal actual support descriptions transport only by the original identity pair maps. -/
theorem pullback_equalityEquiv
    (f : SingularSupports.space X ⟶ SingularSupports.space Y)
    {F F' : Set X} {G G' : Set Y} (hF : F = F') (hG : G = G')
    (hf : f ⁻¹' G ⊆ F) (hf' : f ⁻¹' G' ⊆ F') (n : ℕ) :
    (SingularSupports.equalityEquiv X hF n).toLinearMap.comp (pullback f hf n) =
      (pullback f hf' n).comp (SingularSupports.equalityEquiv Y hG n).toLinearMap := by
  cases hF
  cases hG
  rfl

/-- Forgetting support commutes with the original absolute cochain pullback. -/
@[reassoc]
theorem pullbackComplex_forget
    (f : SingularSupports.space X ⟶ SingularSupports.space Y)
    {F : Set X} {G : Set Y} (h : f ⁻¹' G ⊆ F) :
    pullbackComplex f h ≫ RelativeCochains.inclusion (SingularSupports.boundary X F) =
      RelativeCochains.inclusion (SingularSupports.boundary Y G) ≫ SingularCochains.pullback f :=
  RelativeCochains.pullback_inclusion (TopCat.toSSet.map f) (pairCondition f h)

theorem pullback_forget (f : SingularSupports.space X ⟶ SingularSupports.space Y)
    {F : Set X} {G : Set Y} (h : f ⁻¹' G ⊆ F) (n : ℕ) :
    (SingularSupports.forget X F n).comp (pullback f h n) =
      (SingularCochains.cohomologyPullback f n).hom.comp (SingularSupports.forget Y G n) := by
  change (homologyMap (pullbackComplex f h) n ≫
    homologyMap (RelativeCochains.inclusion (SingularSupports.boundary X F)) n).hom =
      (homologyMap (RelativeCochains.inclusion (SingularSupports.boundary Y G)) n ≫
        homologyMap (SingularCochains.pullback f) n).hom
  rw [← homologyMap_comp, ← homologyMap_comp, pullbackComplex_forget f h]

/-- Support extension and actual pullback commute on the original relative functions. -/
theorem extensionComplex_naturality
    (f : SingularSupports.space X ⟶ SingularSupports.space Y)
    {F₁ F₂ : Set X} {G₁ G₂ : Set Y}
    (hF : F₁ ⊆ F₂) (hG : G₁ ⊆ G₂)
    (h₁ : f ⁻¹' G₁ ⊆ F₁) (h₂ : f ⁻¹' G₂ ⊆ F₂) :
    SingularSupports.extensionComplex Y hG ≫ pullbackComplex f h₂ =
      pullbackComplex f h₁ ≫ SingularSupports.extensionComplex X hF := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  rfl

theorem extension_naturality
    (f : SingularSupports.space X ⟶ SingularSupports.space Y)
    {F₁ F₂ : Set X} {G₁ G₂ : Set Y}
    (hF : F₁ ⊆ F₂) (hG : G₁ ⊆ G₂)
    (h₁ : f ⁻¹' G₁ ⊆ F₁) (h₂ : f ⁻¹' G₂ ⊆ F₂) (n : ℕ) :
    (pullback f h₂ n).comp (SingularSupports.extension Y hG n) =
      (SingularSupports.extension X hF n).comp (pullback f h₁ n) := by
  change (homologyMap (SingularSupports.extensionComplex Y hG) n ≫
    homologyMap (pullbackComplex f h₂) n).hom =
      (homologyMap (pullbackComplex f h₁) n ≫
        homologyMap (SingularSupports.extensionComplex X hF) n).hom
  rw [← homologyMap_comp, ← homologyMap_comp,
    extensionComplex_naturality f hF hG h₁ h₂]

/-- An actual symmetry over the same map fixes the image of supported pullback. -/
theorem pullback_deck_invariant
    (f : SingularSupports.space X ⟶ SingularSupports.space Y)
    (deck : SingularSupports.space X ⟶ SingularSupports.space X)
    {F : Set X} {G : Set Y} (hf : f ⁻¹' G ⊆ F) (hdeck : deck ⁻¹' F ⊆ F)
    (hmap : deck ≫ f = f) (n : ℕ) :
    (pullback deck hdeck n).comp (pullback f hf n) = pullback f hf n :=
  (pullback_comp deck f hdeck hf n).symm.trans
    (pullback_congr hmap (compCondition hdeck hf) hf n)

theorem pullback_deck_invariant_apply
    (f : SingularSupports.space X ⟶ SingularSupports.space Y)
    (deck : SingularSupports.space X ⟶ SingularSupports.space X)
    {F : Set X} {G : Set Y} (hf : f ⁻¹' G ⊆ F) (hdeck : deck ⁻¹' F ⊆ F)
    (hmap : deck ≫ f = f) (n : ℕ) (z : SingularSupports.Supported Y G n) :
    pullback deck hdeck n (pullback f hf n z) = pullback f hf n z :=
  LinearMap.congr_fun (pullback_deck_invariant f deck hf hdeck hmap n) z

section FiniteAssembly

variable (f : SingularSupports.space X ⟶ SingularSupports.space Y)
  (S : Finset Y) (F : Set X) (h : f ⁻¹' (S : Set Y) ⊆ F)

include h

/-- Every actual singleton fiber is contained in the supplied whole-support preimage. -/
theorem fiberSubset (q : ↥(S : Set Y)) : f ⁻¹' ({q.val} : Set Y) ⊆ F := by
  intro x hx
  exact h ((Set.singleton_subset_iff.mpr q.property) hx)

/-- Pullback of an original singleton extension is the original extension of its fiber pullback. -/
theorem pullback_singletonExtension
    (q : ↥(S : Set Y)) (K : Set X)
    (hK : f ⁻¹' ({q.val} : Set Y) ⊆ K) (hKF : K ⊆ F) (n : ℕ)
    (z : SingularSupports.Supported Y ({q.val} : Set Y) n) :
    pullback f h n (SingularSupports.singletonExtension Y S q n z) =
      SingularSupports.extension X hKF n (pullback f hK n z) := by
  simpa only [SingularSupports.singletonExtension, LinearMap.comp_apply] using
    LinearMap.congr_fun (extension_naturality f hKF
      (Set.singleton_subset_iff.mpr q.property) hK h n) z

/-- Fiberwise assembly for any actual choices of containing fiber supports. -/
theorem pullback_assemble_of_fiberSupports
    (K : ↥(S : Set Y) → Set X)
    (hK : ∀ q, f ⁻¹' ({q.val} : Set Y) ⊆ K q) (hKF : ∀ q, K q ⊆ F)
    (n : ℕ) (φ : SingularSupports.Family Y S n) :
    pullback f (F := F) (G := (S : Set Y)) h n (SingularSupports.assemble Y S n φ) =
      ∑ q : ↥(S : Set Y),
        SingularSupports.extension X (F := K q) (G := F) (hKF q) n
          (pullback f (F := K q) (G := ({q.val} : Set Y)) (hK q) n (φ q)) := by
  rw [SingularSupports.assemble_apply, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  exact pullback_singletonExtension f S F h q (K q) (hK q) (hKF q) n (φ q)

/-- Pullback of canonical finite assembly is the actual sum over full singleton preimages. -/
theorem pullback_assemble (n : ℕ) (φ : SingularSupports.Family Y S n) :
    pullback f (F := F) (G := (S : Set Y)) h n (SingularSupports.assemble Y S n φ) =
      ∑ q : ↥(S : Set Y),
        SingularSupports.extension X (F := f ⁻¹' ({q.val} : Set Y)) (G := F)
          (fiberSubset f S F h q) n
          (pullback f (F := f ⁻¹' ({q.val} : Set Y)) (G := ({q.val} : Set Y))
            (Set.Subset.rfl : f ⁻¹' ({q.val} : Set Y) ⊆
            f ⁻¹' ({q.val} : Set Y)) n (φ q)) :=
  pullback_assemble_of_fiberSupports f S F h (fun q ↦ f ⁻¹' ({q.val} : Set Y))
    (fun _ ↦ Set.Subset.rfl) (fiberSubset f S F h) n φ

/-- The fiberwise expression is independently the sum of original pullback/extension linear maps. -/
def fiberAssembly (n : ℕ) :
    SingularSupports.Family Y S n →ₗ[ℚ] SingularSupports.Supported X F n :=
  ∑ q : ↥(S : Set Y),
    (SingularSupports.extension X (F := f ⁻¹' ({q.val} : Set Y)) (G := F)
      (fiberSubset f S F h q) n).comp
      ((pullback f (F := f ⁻¹' ({q.val} : Set Y)) (G := ({q.val} : Set Y))
          (Set.Subset.rfl : f ⁻¹' ({q.val} : Set Y) ⊆ f ⁻¹' ({q.val} : Set Y)) n).comp
        (LinearMap.proj q : SingularSupports.Family Y S n →ₗ[ℚ]
          SingularSupports.Supported Y ({q.val} : Set Y) n))

theorem fiberAssembly_apply (n : ℕ) (φ : SingularSupports.Family Y S n) :
    fiberAssembly f S F h n φ =
      ∑ q : ↥(S : Set Y),
        SingularSupports.extension X (F := f ⁻¹' ({q.val} : Set Y)) (G := F)
          (fiberSubset f S F h q) n
          (pullback f (F := f ⁻¹' ({q.val} : Set Y)) (G := ({q.val} : Set Y))
            (Set.Subset.rfl : f ⁻¹' ({q.val} : Set Y) ⊆
            f ⁻¹' ({q.val} : Set Y)) n (φ q)) := by
  simp only [fiberAssembly, LinearMap.sum_apply, LinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro q _
  rfl

theorem pullback_assemble_map (n : ℕ) :
    (pullback f h n).comp (SingularSupports.assemble Y S n) = fiberAssembly f S F h n := by
  apply LinearMap.ext
  intro φ
  change pullback f h n (SingularSupports.assemble Y S n φ) = fiberAssembly f S F h n φ
  rw [fiberAssembly_apply f S F h n φ]
  exact pullback_assemble f S F h n φ

end FiniteAssembly

end HodgeConjecture.SingularSupportsPullback

end
