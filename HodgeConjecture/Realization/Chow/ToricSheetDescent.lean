module

public import HodgeConjecture.Boundary.Sheets.GaloisSheets
public import HodgeConjecture.Correspondence.FiniteGroupProjector
public import HodgeConjecture.Geometry.DiagonalOrbitLocus
public import HodgeConjecture.Realization.Chow.ToricTransposeExclusion

/-!
# Excluding symmetric probes by descent along sheet permutations

The flip at the source forces the closed image of a surviving quadratic
into the toric boundary. A transitive group cannot preserve this image
on an irreducible parameter scheme. We separate a condition on the
comparison modulo cycles from a condition on transport of the images.
The transport can be supplied by deck transformations of the source.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ToricResidualExclusion

open AlgebraicGeometry CategoryTheory DiagonalToric SchemeCorrespondence
open SplitChowCorrespondence SplitResidualProbes SplitDiagonalAction SplitResidualObstruction

variable {I : Type} [Fintype I] [DecidableEq I] {G : Type*} [Group G]
    (K : Type) [Field K] {Z H : Type*} [AddCommGroup Z] [Module ℚ Z]
    [AddCommGroup H] [Module ℚ H] (cl : Z →ₗ[ℚ] H) (L : EndAlgebra K I →ₗ[ℚ] H)
    {Y : Scheme.{0}} (S : Support K cl L Y) (ρ : G →* Equiv.Perm I)

local notation "q" => obstruction K cl L
local notation "Q" => quadratic K

/-- Relabeling carries the first closed image into the relabeled one.
The two quotient vectors are allowed to differ. -/
def RelabelsProbe (P : I → I → EndAlgebra K I) : Prop :=
  ∀ (g : G) (i j : I), i ≠ j → ∀ (ha : q (P i j) ≠ 0)
    (hb : q (P (ρ g i) (ρ g j)) ≠ 0),
    Set.MapsTo (relabel ℚ (ρ g)) (locus K cl L S ha) (locus K cl L S hb)

/-- A deck transformation can move the parameter while relabeling both
endpoints. No parameter is required to be fixed. -/
theorem relabelsProbe_of_deck (P : I → I → EndAlgebra K I)
    {T : Scheme.{0}} {p : Y ⟶ T}
    (d : FiniteDeckAction p G)
    (hd : ∀ (g : G) (i j : I), i ≠ j → ∀ (ha : q (P i j) ≠ 0)
      (hb : q (P (ρ g i) (ρ g j)) ≠ 0),
      S.point _ ha ≫ relabel ℚ (ρ g) = (d g).toSchemeHom ≫ S.point _ hb) :
    RelabelsProbe K cl L S ρ P := by
  intro g i j hij ha hb
  apply Set.MapsTo.closure _ (relabel ℚ (ρ g)).continuous
  rintro _ ⟨y, rfl⟩
  exact ⟨((d g).toSchemeHom : Y ⟶ Y) y, congrArg (fun f : Y ⟶ variety ℚ I ↦ f y) (hd g i j hij ha hb).symm⟩

/-- Transport for the symmetric part of each pair of edges. -/
abbrev RelabelsQuadratics : Prop := RelabelsProbe K cl L S ρ (quadratic K)

/-- The quotient comparison only needs to descend up to sign, and only
on symmetric pairs. -/
def QuadraticsDescend : Prop :=
  ∀ (g : G) (i j : I), i ≠ j →
    q (Q (ρ g i) (ρ g j)) = q (Q i j) ∨ q (Q (ρ g i) (ρ g j)) = -q (Q i j)

/-- The trace may be invariant only modulo the target cycle image.
It suffices to compare the given L with the trace on the quadratics. -/
theorem quadraticsDescend_of_trace {W : Type*} [AddCommGroup W] [Module ℚ W]
    (u : I → I → W) (σ : G →* Module.End ℚ W) (tr : W →ₗ[ℚ] H)
    (hu : ∀ (g : G) (i j : I), i ≠ j → u (ρ g i) (ρ g j) = σ g (u i j))
    (ht : ∀ (g : G) w, tr (σ g w) - tr w ∈ LinearMap.range cl)
    (hc : ∀ i j : I, i ≠ j → L (Q i j) - tr (u i j) ∈ LinearMap.range cl) :
    QuadraticsDescend K cl L ρ := by
  intro g i j hij
  left
  have he (a b : I) (hab : a ≠ b) :
      q (Q a b) = (LinearMap.range cl).mkQ (tr (u a b)) := by
    change (LinearMap.range cl).mkQ _ = _
    rw [← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hc a b hab)
  rw [he _ _ ((ρ g).injective.ne hij), he i j hij, hu g i j hij, ← sub_eq_zero, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (ht g _)

/-- On two labels every permutation fixes the unordered pair. -/
theorem quadraticsDescend_of_two (hpair : ∀ i j t : I, i ≠ j → t = i ∨ t = j) :
    QuadraticsDescend K cl L ρ := by
  intro g i j hij
  left
  have hne := (ρ g).injective.ne hij
  rcases hpair i j (ρ g i) hij with hi | hi <;>
    rcases hpair i j (ρ g j) hij with hj | hj
  · exact (hne (hi.trans hj.symm)).elim
  · rw [hi, hj]
  · rw [hi, hj, quadratic_eq K hij.symm, quadratic_eq K hij, add_comm (edge K j i)]
  · exact (hne (hi.trans hj.symm)).elim

variable [IrreducibleSpace Y]

/-- A nonzero residual negated by one flip cannot have a transitive
relabeling group preserving its irreducible closed image. -/
theorem probe_not_stable (htrans : ∀ a b : I, ∃ g, ρ g a = b)
    {i j : I} (hij : i ≠ j) {x : EndAlgebra K I} (hx : x ∈ residual K I)
    (hf : q (conjugate K (SplitDiagonalAction.flip i) x) = -q x)
    (ha : q x ≠ 0) :
    ¬ ∀ g, Set.MapsTo (relabel ℚ (ρ g)) (locus K cl L S ha) (locus K cl L S ha) := by
  intro hr
  have hz : IsIrreducible (locus K cl L S ha) := by
    apply IsIrreducible.closure
    simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ Y).image (S.point _ ha)
        (S.point _ ha).continuous.continuousOn
  obtain ⟨z, hz', hs⟩ := meets_chart_of_relabel ℚ ρ htrans i hz hr
  have hb : q (conjugate K (SplitDiagonalAction.flip i) x) ≠ 0 := by
    rw [hf]
    exact neg_ne_zero.mpr ha
  have same : ∀ b (h : b ≠ 0), b = -q x → S.point _ h = S.point _ ha := by
    rintro _ _ rfl
    exact S.neg _ ha
  have hact := (S.equivariant i x hx ha hb).trans (same _ hb hf)
  have hclosed : locus K cl L S ha ⊆
      (Proj.basicOpen (grades ℚ I) (entry ℚ i i)).carrierᶜ := by
    apply closure_minimal _ (Proj.basicOpen (grades ℚ I) (entry ℚ i i)).isOpen.isClosed_compl
    rintro _ ⟨y, rfl⟩
    exact not_mem_chart_of_translation_fixed ℚ i (flipCharacter i)
      (flipCharacter_ne_one hij) (S.point _ ha) hact y
  exact hclosed hz' hs

/-- For any survivor some sheet relabeling must change the quotient
vector even after allowing negation. -/
theorem probe_survivor_moves (P : I → I → EndAlgebra K I)
    (htrans : ∀ a b : I, ∃ g, ρ g a = b)
    (hr : RelabelsProbe K cl L S ρ P)
    {i j : I} (hij : i ≠ j) (hx : P i j ∈ residual K I)
    (hf : q (conjugate K (SplitDiagonalAction.flip i) (P i j)) = -q (P i j))
    (ha : q (P i j) ≠ 0) :
    ∃ g, q (P (ρ g i) (ρ g j)) ≠ q (P i j) ∧ q (P (ρ g i) (ρ g j)) ≠ -q (P i j) := by
  by_contra! h
  apply probe_not_stable K cl L S ρ htrans hij hx hf ha
  intro g
  have hsign : q (P (ρ g i) (ρ g j)) = q (P i j) ∨ q (P (ρ g i) (ρ g j)) = -q (P i j) :=
    or_iff_not_imp_left.mpr (h g)
  have hb : q (P (ρ g i) (ρ g j)) ≠ 0 := by
    rcases hsign with e | e
    · rw [e]
      exact ha
    · rw [e]
      exact neg_ne_zero.mpr ha
  have same : ∀ b (h' : b ≠ 0), b = q (P i j) ∨ b = -q (P i j) →
      locus K cl L S h' = locus K cl L S ha := by
    rintro _ _ (rfl | rfl)
    · rfl
    · unfold locus
      rw [S.neg]
  have hm := hr g i j hij ha hb
  rw [same _ hb hsign] at hm
  exact hm

/-- A surviving quadratic must have a translate outside its two signs. -/
theorem quadratic_survivor_moves (htrans : ∀ a b : I, ∃ g, ρ g a = b)
    (hr : RelabelsQuadratics K cl L S ρ)
    {i j : I} (hij : i ≠ j) (ha : q (Q i j) ≠ 0) :
    ∃ g, q (Q (ρ g i) (ρ g j)) ≠ q (Q i j) ∧ q (Q (ρ g i) (ρ g j)) ≠ -q (Q i j) := by
  have hf : q (conjugate K (SplitDiagonalAction.flip i) (Q i j)) = -q (Q i j) := by
    rw [quadratic_eq K hij, map_neg, map_add, map_neg, map_add, flip_edge K cl L hij,
      flip_reverse_edge K cl L hij, map_neg, map_add, neg_add]
    simp only [neg_neg]
  exact probe_survivor_moves K cl L S ρ (quadratic K) htrans hr hij
    (meet_mem_residual K (probe_mem_residual K i) _) hf ha

/-- Under transport, descent is exactly the vanishing of the quadratic
obstruction. Transitivity on ordered pairs is unnecessary. -/
theorem quadraticsDescend_iff (htrans : ∀ a b : I, ∃ g, ρ g a = b)
    (hr : RelabelsQuadratics K cl L S ρ) :
    QuadraticsDescend K cl L ρ ↔ ∀ i j : I, i ≠ j → q (Q i j) = 0 := by
  constructor
  · intro hd i j hij
    by_contra ha
    obtain ⟨g, h₁, h₂⟩ := quadratic_survivor_moves K cl L S ρ htrans hr hij ha
    exact (hd g i j hij).elim h₁ h₂
  · intro hv g i j hij
    exact .inl ((hv _ _ ((ρ g).injective.ne hij)).trans (hv _ _ hij).symm)

/-- Every permutation of two sheets preserves the symmetric probe and
preserves the antisymmetric one up to sign. Transport of both supports
therefore excludes all ordered edges without a Betti sign calculation. -/
theorem vanishes_of_two_sheet_transport (htrans : ∀ a b : I, ∃ g, ρ g a = b)
    (hpair : ∀ i j t : I, i ≠ j → t = i ∨ t = j)
    (hq : RelabelsQuadratics K cl L S ρ) (hc : RelabelsProbe K cl L S ρ (cubic K)) :
    Vanishes K cl L := by
  intro i j hij
  have h₁ := (quadraticsDescend_iff K cl L S ρ htrans hq).mp
    (quadraticsDescend_of_two K cl L ρ hpair) i j hij
  have h₂ : q (cubic K i j) = 0 := by
    by_contra ha
    have hx : cubic K i j ∈ residual K I := by
      rw [cubic_eq K hij]
      exact (residual K I).sub_mem (edge_mem_residual K hij.symm) (edge_mem_residual K hij)
    have hf : q (conjugate K (SplitDiagonalAction.flip i) (cubic K i j)) = -q (cubic K i j) := by
      rw [cubic_eq K hij, map_sub, map_sub, flip_reverse_edge K cl L hij, flip_edge K cl L hij,
        map_sub, neg_sub, neg_sub_neg]
    obtain ⟨g, hn, hm⟩ := probe_survivor_moves K cl L S ρ (cubic K) htrans hc hij hx hf ha
    have hne := (ρ g).injective.ne hij
    rcases hpair i j (ρ g i) hij with hi | hi <;>
      rcases hpair i j (ρ g j) hij with hj | hj
    · exact hne (hi.trans hj.symm)
    · exact hn (by rw [hi, hj])
    · apply hm
      rw [hi, hj, cubic_eq K hij.symm, cubic_eq K hij, ← map_neg, neg_sub]
    · exact hne (hi.trans hj.symm)
  rw [edge_reconstruction K hij, map_smul, map_add, h₁, h₂, add_zero, smul_zero]

section Sheets

open CollisionFoundations

variable {Γ : Type} [Group Γ] (D : Subgroup Γ)

/-- The full set of Galois sheets, including the distinguished sheet. -/
abbrev sheetPerm : Γ →* Equiv.Perm (GaloisSheets D) :=
  MulAction.toPermHom Γ (GaloisSheets D)

theorem sheetPerm_transitive (a b : GaloisSheets D) : ∃ g, sheetPerm D g a = b :=
  MulAction.exists_smul_eq Γ a b

variable [Fintype (GaloisSheets D)] [DecidableEq (GaloisSheets D)]
    (L' : EndAlgebra K (GaloisSheets D) →ₗ[ℚ] H) (S' : Support K cl L' Y)

/-- The full coset action needs no hypothesis on orbits of pairs. -/
theorem quadratic_zero_of_sheet_descent (hr : RelabelsQuadratics K cl L' S' (sheetPerm D))
    (hd : QuadraticsDescend K cl L' (sheetPerm D)) :
    ∀ i j : GaloisSheets D, i ≠ j → obstruction K cl L' (quadratic K i j) = 0 :=
  (quadraticsDescend_iff K cl L' S' (sheetPerm D) (sheetPerm_transitive D) hr).mp hd

end Sheets

end HodgeConjecture.ToricResidualExclusion
