module

public import HodgeConjecture.Geometry.DiagonalSheetLabel
public import HodgeConjecture.Realization.Chow.ToricSheetDescent

/-!
# The clopen obstruction to transporting two-sheet supports

On the regular split torsor the deck action permutes the components.
On an arbitrary test scheme, a surviving probe forces a morphism fixed
by all label flips and equivariant under its unordered pair stabilizer.
For two sheets, such a morphism gives a locally constant equivariant
choice of a sheet. Conversely that choice suffices for transport, for
every comparison. The geometric requirement concerns the parameter
scheme independently of the target cycle map.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ToricResidualExclusion

open AlgebraicGeometry CategoryTheory DiagonalToric SchemeCorrespondence
open SplitChowCorrespondence SplitResidualProbes SplitDiagonalAction SplitResidualObstruction

variable {I G : Type} [Fintype I] [DecidableEq I] [Group G]
    (K : Type) [Field K] {Z H : Type*} [AddCommGroup Z] [Module ℚ Z]
    [AddCommGroup H] [Module ℚ H] (cl : Z →ₗ[ℚ] H) (L : EndAlgebra K I →ₗ[ℚ] H)
    {Y T : Scheme.{0}} (S : Support K cl L Y) (ρ : G →* Equiv.Perm I)
    {p : Y ⟶ T} (d : FiniteDeckAction p G)

local notation "q" => obstruction K cl L

/-- Transport of the actual scheme morphisms for one family of probes. -/
def DeckTransports (P : I → I → EndAlgebra K I) : Prop :=
  ∀ (g : G) (i j : I), i ≠ j → ∀ (ha : q (P i j) ≠ 0)
    (hb : q (P (ρ g i) (ρ g j)) ≠ 0),
    S.point _ ha ≫ relabel ℚ (ρ g) = (d g).toSchemeHom ≫ S.point _ hb

theorem DeckTransports.relabels {P : I → I → EndAlgebra K I}
    (h : DeckTransports K cl L S ρ d P) : RelabelsProbe K cl L S ρ P :=
  relabelsProbe_of_deck K cl L S ρ P d h

/-- Every flip acts by the same sign on an edge and its reverse. -/
private theorem flip_both {i j : I} (hij : i ≠ j) (t : I) :
    let A := conjugate K (SplitDiagonalAction.flip t)
    (A (edge K i j) = edge K i j ∧ A (edge K j i) = edge K j i) ∨
    (A (edge K i j) = -edge K i j ∧ A (edge K j i) = -edge K j i) := by
  dsimp only
  by_cases hi : i = t
  · subst t
    right
    simp [conjugate_edge, SplitDiagonalAction.flip, hij.symm]
  by_cases hj : j = t
  · subst t
    right
    simp [conjugate_edge, SplitDiagonalAction.flip, hij]
  left
  simp [conjugate_edge, SplitDiagonalAction.flip, hi, hj]

private theorem signed_point {x z : EndAlgebra K I} (ha : q x ≠ 0) (hz : z = x ∨ z = -x) :
    ∃ hb : q z ≠ 0, S.point _ hb = S.point _ ha := by
  rcases hz with rfl | rfl
  · exact ⟨ha,rfl⟩
  · simp only [map_neg]
    exact ⟨neg_ne_zero.mpr ha,S.neg _ ha⟩

/-- The two possible permutations of the endpoints of a fixed unordered pair. -/
def PreservesPair (e : Equiv.Perm I) (i j : I) : Prop :=
  (e i = i ∧ e j = j) ∨ (e i = j ∧ e j = i)

private theorem signed_probe_map {P : I → I → EndAlgebra K I}
    {i j : I}
    (hx : P i j ∈ residual K I) (ha : q (P i j) ≠ 0)
    (hs : P j i = P i j ∨ P j i = -P i j)
    (hf : ∀ t, let z := conjugate K (SplitDiagonalAction.flip t) (P i j)
               z = P i j ∨ z = -P i j) :
    (∀ t, S.point _ ha ≫ flipAction t = S.point _ ha) ∧
      ∀ e, PreservesPair e i j → ∃ hb : q (P (e i) (e j)) ≠ 0, S.point _ hb = S.point _ ha := by
  refine ⟨fun t ↦ ?_, fun e hg ↦ ?_⟩
  · obtain ⟨hb,he⟩ := signed_point K cl L S ha (hf t)
    exact (S.equivariant t _ hx ha hb).trans he
  · have hz : P (e i) (e j) = P i j ∨ P (e i) (e j) = -P i j := by
      rcases hg with ⟨a,b⟩ | ⟨a,b⟩
      · exact .inl (by rw [a,b])
      · rwa [a,b]
    exact signed_point K cl L S ha hz

/-- For each surviving edge choose a surviving probe of definite swap sign.
The support map is fixed by all flips and unchanged by reindexing the
probe by any permutation preserving the pair. -/
theorem signed_probe_of_survivor {i j : I} (hij : i ≠ j) (ha : q (edge K i j) ≠ 0) :
    ∃ P : I → I → EndAlgebra K I, (P = quadratic K ∨ P = cubic K) ∧
      ∃ hp : q (P i j) ≠ 0, (∀ t, S.point _ hp ≫ flipAction t = S.point _ hp) ∧
        ∀ e, PreservesPair e i j → ∃ hb : q (P (e i) (e j)) ≠ 0, S.point _ hb = S.point _ hp := by
  by_cases h₁ : q (quadratic K i j) = 0
  · have h₂ : q (cubic K i j) ≠ 0 := by
      intro hz
      apply ha
      rw [edge_reconstruction K hij, map_smul, map_add, h₁, hz, add_zero, smul_zero]
    refine ⟨cubic K,.inr rfl,h₂,signed_probe_map K cl L S (P := cubic K)
      (i := i) (j := j) ?_ h₂ (.inr ?_) ?_⟩
    · rw [cubic_eq K hij]
      exact (residual K I).sub_mem (edge_mem_residual K hij.symm) (edge_mem_residual K hij)
    · rw [cubic_eq K hij, cubic_eq K hij.symm, neg_sub]
    · intro t
      dsimp only
      rw [cubic_eq K hij, map_sub]
      rcases flip_both K hij t with ⟨h,h'⟩ | ⟨h,h'⟩
      · exact .inl (by rw [h,h'])
      · exact .inr (by rw [h,h', neg_sub_neg, neg_sub])
  · refine ⟨quadratic K,.inl rfl,h₁,signed_probe_map K cl L S (P := quadratic K)
      (i := i) (j := j) (meet_mem_residual K (probe_mem_residual K i) _) h₁ (.inl ?_) ?_⟩
    · rw [quadratic_eq K hij, quadratic_eq K hij.symm, add_comm (edge K j i)]
    · intro t
      dsimp only
      rw [quadratic_eq K hij, map_neg, map_add]
      rcases flip_both K hij t with ⟨h,h'⟩ | ⟨h,h'⟩
      · exact .inl (by rw [h,h'])
      · exact .inr (by simp only [h,h', neg_add, neg_neg])

/-- Any surviving ordered edge gives a fixed family for the subgroup
preserving its unordered endpoints, without global descent up to sign. -/
theorem fixed_map_of_survivor (hq : DeckTransports K cl L S ρ d (quadratic K))
    (hc : DeckTransports K cl L S ρ d (cubic K)) {i j : I} (hij : i ≠ j)
    (ha : q (edge K i j) ≠ 0) :
    ∃ f : Y ⟶ variety ℚ I, (∀ t, f ≫ flipAction t = f) ∧
      ∀ g, PreservesPair (ρ g) i j → f ≫ relabel ℚ (ρ g) = (d g).toSchemeHom ≫ f := by
  obtain ⟨P,hP,hp,hf,hs⟩ := signed_probe_of_survivor K cl L S hij ha
  have h : DeckTransports K cl L S ρ d P := by
    rcases hP with rfl | rfl
    · exact hq
    · exact hc
  refine ⟨S.point _ hp,hf,fun g hg ↦ ?_⟩
  obtain ⟨hb,he⟩ := hs _ hg
  rw [h g i j hij hp hb, he]

variable (hpair : ∀ i j t : I, i ≠ j → t = i ∨ t = j)

include hpair in
/-- If the parameter scheme admits no equivariant choice of a sheet,
transport of both probes suffices. No irreducibility or coverage is used. -/
theorem vanishes_of_no_sheetLabel (hn : ¬ HasSheetLabel ρ (fun g ↦ (d g).toSchemeHom))
    (hq : DeckTransports K cl L S ρ d (quadratic K))
    (hc : DeckTransports K cl L S ρ d (cubic K)) : Vanishes K cl L := by
  intro i j hij
  by_contra ha
  obtain ⟨f,hf,he⟩ := fixed_map_of_survivor K cl L S ρ d hq hc hij ha
  apply hn
  apply sheetLabel_of_boundary ρ _ ℚ hpair i f
  · exact not_mem_chart_of_translation_fixed ℚ i (flipCharacter i)
      (flipCharacter_ne_one hij) f (hf i)
  · intro g
    apply he g
    have hne := (ρ g).injective.ne hij
    rcases hpair i j (ρ g i) hij with hi | hi <;>
      rcases hpair i j (ρ g j) hij with hj | hj
    · exact (hne (hi.trans hj.symm)).elim
    · exact .inl ⟨hi,hj⟩
    · exact .inr ⟨hi,hj⟩
    · exact (hne (hi.trans hj.symm)).elim

include hpair in
theorem vanishes_of_connected_deck [Nontrivial I] [ConnectedSpace Y]
    (ht : ∀ i j : I, ∃ g, ρ g i = j)
    (hq : DeckTransports K cl L S ρ d (quadratic K))
    (hc : DeckTransports K cl L S ρ d (cubic K)) : Vanishes K cl L :=
  vanishes_of_no_sheetLabel K cl L S ρ d hpair (no_sheetLabel_of_connected ρ _ ht) hq hc

/-- Package a fixed family, independently of the obstruction. -/
def supportOfFixed (f : Y ⟶ variety ℚ I) (hf : ∀ i, f ≫ flipAction i = f) :
    Support K cl L Y where
  point _ _ := f
  neg _ _ := rfl
  equivariant t _ _ _ _ := hf t

include hpair in
/-- Two-sheet transport can be constructed for arbitrary comparisons
on a labeled scheme. On an unlabeled scheme it is equivalent to vanishing. -/
theorem exists_deckSupport_iff [Nontrivial I] (b : T ⟶ Spec (.of ℚ)) :
    (∃ S : Support K cl L Y, DeckTransports K cl L S ρ d (quadratic K) ∧
      DeckTransports K cl L S ρ d (cubic K)) ↔
    Vanishes K cl L ∨ HasSheetLabel ρ (fun g ↦ (d g).toSchemeHom) := by
  constructor
  · rintro ⟨S,hq,hc⟩
    exact or_iff_not_imp_right.mpr fun hn ↦
      vanishes_of_no_sheetLabel K cl L S ρ d hpair hn hq hc
  · rintro (hv | hs)
    · obtain ⟨i,j,hij⟩ := exists_pair_ne I
      let f := p ≫ b ≫ vertex ℚ hij
      have hf (t : I) : f ≫ flipAction t = f := by
        unfold f
        rw [Category.assoc, Category.assoc, show vertex ℚ hij ≫ flipAction t =
          vertex ℚ hij from vertex_act ℚ hij (flipCharacter t)]
      refine ⟨supportOfFixed K cl L f hf, ?_, ?_⟩
      · intro g a c hac ha
        exact (ha (by rw [quadratic_eq K hac, map_neg, map_add, hv a c hac,
          hv c a hac.symm, add_zero, neg_zero])).elim
      · intro g a c hac ha
        exact (ha (by rw [cubic_eq K hac, map_sub, hv a c hac, hv c a hac.symm, sub_self])).elim
    · obtain ⟨f,hf,he⟩ := exists_vertex_map_of_sheetLabel ρ
        (fun g ↦ (d g).toSchemeHom) ℚ hpair (p ≫ b)
        (fun g ↦ DeckTransformation.toSchemeHom_comp_assoc p (d g) b) hs
      exact ⟨supportOfFixed K cl L f (fun t ↦ hf (flipCharacter t)),
        fun g _ _ _ _ _ ↦ he g, fun g _ _ _ _ _ ↦ he g⟩

end HodgeConjecture.ToricResidualExclusion
