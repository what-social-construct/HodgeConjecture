module

public import HodgeConjecture.Correspondence.Examples.SplitGaloisSheets
public import HodgeConjecture.Geometry.DiagonalVertexRelabel
public import HodgeConjecture.Realization.Chow.ToricSheetDescent

/-!
# A transported family of vertices on the regular split torsor

Each component of the regular split scheme carries a translate of one
ordered vertex. Left translation of the components realizes simultaneous
relabeling of the endpoints. The resulting support works for every
comparison, including those with nonzero obstructions. For a nontrivial
group the parameter scheme is disconnected, so the irreducibility
hypothesis of the sheet exclusion theorem is essential here.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.SplitDeckSupport

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DiagonalToric SplitPointGeometry SplitGaloisSheets
open SplitChowCorrespondence ToricResidualExclusion

variable {G I : Type} [Group G] [Fintype G] [DecidableEq I]
    (ρ : G →* Equiv.Perm I) {i j : I} (hij : i ≠ j)

/-- On component `g` take the vertex of the pair `(ρ g i, ρ g j)`. -/
def orbit : scheme ℂ G ⟶ variety ℚ I :=
  inv (sigmaSpec (fun _ : G ↦ CommRingCat.of ℂ)) ≫
    Sigma.desc (fun g : G ↦ Spec.map (CommRingCat.ofHom (algebraMap ℚ ℂ)) ≫
      vertex ℚ ((ρ g).injective.ne hij))

theorem orbit_component (g : G) :
    pointInclusion ℂ G g ≫ orbit ρ hij =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ ℂ)) ≫ vertex ℚ ((ρ g).injective.ne hij) := by
  have he : pointInclusion ℂ G g = Sigma.ι _ g ≫
      sigmaSpec (fun _ : G ↦ CommRingCat.of ℂ) :=
    (ι_sigmaSpec (fun _ : G ↦ CommRingCat.of ℂ) g).symm
  rw [he, orbit, Category.assoc, IsIso.hom_inv_id_assoc, Sigma.ι_comp_desc]

theorem orbit_supported (g : G) (x : Spec (.of ℂ)) :
    supported ℚ (orbit ρ hij (pointInclusion ℂ G g x)) (ρ g i) (ρ g j) := by
  change supported ℚ ((pointInclusion ℂ G g ≫ orbit ρ hij) x) _ _
  rw [orbit_component]
  exact supported_vertex ℚ ((ρ g).injective.ne hij) _

omit [Group G] in
private theorem component_ext {T : Scheme.{0}} {f g : scheme ℂ G ⟶ T}
    (h : ∀ a, pointInclusion ℂ G a ≫ f = pointInclusion ℂ G a ≫ g) : f = g := by
  apply (cancel_epi (sigmaSpec (fun _ : G ↦ CommRingCat.of ℂ))).mp
  apply Sigma.hom_ext
  intro a
  rw [ι_sigmaSpec_assoc, ι_sigmaSpec_assoc]
  exact h a

/-- Relabeling the toric variety agrees with changing the parameter
by the actual deck transformation of the regular torsor. -/
theorem orbit_deck (a : G) :
    orbit ρ hij ≫ relabel ℚ (ρ a) = (regularAction G a).toSchemeHom ≫ orbit ρ hij := by
  apply component_ext
  intro g
  rw [← Category.assoc, orbit_component, Category.assoc, vertex_relabel,
    regularAction, deckAction_toSchemeHom, pointInclusion_comp_mapOfFunction_assoc,
    orbit_component]
  change _ = _ ≫ vertex ℚ ((ρ (a * g)).injective.ne hij)
  rw [map_mul]

theorem orbit_flip (t : I) : orbit ρ hij ≫ flipAction t = orbit ρ hij := by
  apply component_ext
  intro g
  rw [← Category.assoc, orbit_component, Category.assoc]
  exact congrArg (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℂ)) ≫ ·)
    (vertex_act ℚ ((ρ g).injective.ne hij) (flipCharacter t))

variable [Fintype I]

/-- Under transitive relabeling the closed image itself fails
irreducibility. Its stability under the deck group would otherwise
force an intersection with the chart excluded by the flip. -/
theorem orbit_closure_not_irreducible (ht : ∀ a b : I, ∃ g, ρ g a = b) :
    ¬ IsIrreducible (closure (Set.range (orbit ρ hij))) := by
  intro hz
  have hm (g : G) : Set.MapsTo (relabel ℚ (ρ g)) (closure (Set.range (orbit ρ hij)))
      (closure (Set.range (orbit ρ hij))) := by
    apply Set.MapsTo.closure _ (relabel ℚ (ρ g)).continuous
    rintro _ ⟨y,rfl⟩
    exact ⟨((regularAction G g).toSchemeHom : scheme ℂ G ⟶ scheme ℂ G) y,
      congrArg (fun f : scheme ℂ G ⟶ variety ℚ I ↦ f y) (orbit_deck ρ hij g).symm⟩
  obtain ⟨z,hz',hs⟩ := meets_chart_of_relabel ℚ ρ ht i hz hm
  have hclosed : closure (Set.range (orbit ρ hij)) ⊆
      (Proj.basicOpen (grades ℚ I) (entry ℚ i i)).carrierᶜ := by
    apply closure_minimal _ (Proj.basicOpen (grades ℚ I) (entry ℚ i i)).isOpen.isClosed_compl
    rintro _ ⟨y,rfl⟩
    exact not_mem_chart_of_translation_fixed ℚ i (flipCharacter i)
      (flipCharacter_ne_one hij) (orbit ρ hij) (orbit_flip ρ hij i) y
  exact hclosed hz' hs

variable (K : Type) [Field K]
    {Z H : Type*} [AddCommGroup Z] [Module ℚ Z] [AddCommGroup H] [Module ℚ H]
    (cl : Z →ₗ[ℚ] H) (L : EndAlgebra K I →ₗ[ℚ] H)

/-- The family varies with the parameter and is independent of the
nonzero quotient class. -/
def support : ToricResidualExclusion.Support K cl L (scheme ℂ G) where
  point _ _ := orbit ρ hij
  neg _ _ := rfl
  equivariant t _ _ _ _ := orbit_flip ρ hij t

theorem relabels (P : I → I → EndAlgebra K I) :
    RelabelsProbe K cl L (support ρ hij K cl L) ρ P := by
  apply relabelsProbe_of_deck K cl L _ ρ P (regularAction G)
  intro a _ _ _ _ _
  exact orbit_deck ρ hij a

end HodgeConjecture.SplitDeckSupport
