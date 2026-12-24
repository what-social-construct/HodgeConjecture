module

public import HodgeConjecture.Correspondence.GraphChowAlgebra
public import HodgeConjecture.Realization.Chow.ToricPairStabilizer
public import HodgeConjecture.Realization.ToricProbeSigns

/-!
# A sheet descent criterion for the symmetric obstruction

The graph-Chow projector supplies one way to make the comparison
invariant on quadratic probes. Transport of their closed toric images
is a separate geometric input. Combine this with the negative-sign
test on the cubic probes and the existing Hodge coverage condition.
When unordered pair stabilizers fix at most one label, transporting
both families gives a second criterion on connected parameter schemes.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ToricResidualExclusion

open AlgebraicGeometry CategoryTheory SchemeCorrespondence
open SplitChowCorrespondence SplitResidualProbes SplitResidualObstruction

variable {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
    {Z H : Type*} [AddCommGroup Z] [Module ℚ Z] [AddCommGroup H] [Module ℚ H]
    (K : Type) [Field K] (cl : Z →ₗ[ℚ] H) (L : EndAlgebra K I →ₗ[ℚ] H)
    (ρ : G →* Equiv.Perm I)
    {Y T : Scheme.{0}} (p : Y ⟶ T) (b : T ⟶ Spec (.of K))
    [IsSeparated p] [IsIntegral Y] [LocallyOfFiniteType (p ≫ b)]
    [LocallyOfFiniteType (graphPairStructure K p b)] [IsNoetherian (Limits.pullback p p)]
    (d : FiniteDeckAction p G)

/-- The actual deck graph projector removes the choice of translate
before mapping to the target. -/
theorem quadraticsDescend_of_graph_average {W : Type*} [AddCommGroup W] [Module ℚ W]
    (R : GraphChowAlgebra K p b →ₐ[ℚ] Module.End ℚ W)
    (u : I → I → W) (T' : W →ₗ[ℚ] H)
    (hu : ∀ (g : G) (i j : I), i ≠ j →
      u (ρ g i) (ρ g j) = R (graphChowGenerator K p b (d g)) (u i j))
    (hc : ∀ i j : I, i ≠ j →
      L (quadratic K i j) - T' (R (graphChowAveragingProjector K p b d) (u i j)) ∈
        LinearMap.range cl) :
    QuadraticsDescend K cl L ρ := by
  let P := graphChowAveragingProjector K p b d
  have he (i j : I) (hij : i ≠ j) : obstruction K cl L (quadratic K i j) =
      (LinearMap.range cl).mkQ (T' (R P (u i j))) := by
    rw [obstruction, LinearMap.comp_apply, ← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hc i j hij)
  intro g i j hij
  left
  rw [he _ _ ((ρ g).injective.ne hij), he i j hij, hu g i j hij,
    ← Module.End.mul_apply, ← map_mul, show P * graphChowGenerator K p b (d g) = P from
      graphChowAverage_mul_generator K p b d g]

end HodgeConjecture.ToricResidualExclusion

namespace HodgeConjecture.ToricSupportedComparison

open AlgebraicGeometry SplitChowCorrespondence SplitResidualProbes
open SplitResidualObstruction ToricResidualExclusion

variable {I : Type} [Fintype I] [DecidableEq I] {G : Type*} [Group G]
    {Z H : Type*} [AddCommGroup Z] [Module ℚ Z] [AddCommGroup H] [Module ℚ H]
    (K : Type) [Field K] (cl : Z →ₗ[ℚ] H) (L : EndAlgebra K I →ₗ[ℚ] H)
    {Y : Scheme.{0}} [IrreducibleSpace Y] (S : ToricResidualExclusion.Support K cl L Y)
    {k : ℕ} (D : Comparison K cl L S (k + 1))

include D in
/-- Transitive sheet descent handles the quadratic probes and the signed
Betti calculation handles the cubic ones. -/
theorem vanishes_of_sheet_descent (ρ : G →* Equiv.Perm I)
    (ht : ∀ i j : I, ∃ g, ρ g i = j) (hr : RelabelsQuadratics K cl L S ρ)
    (hd : QuadraticsDescend K cl L ρ)
    (hm : OnOpposites (I := I) fun F ↦ supportedMinus F (k + 1) = ⊥) :
    Vanishes K cl L := by
  intro i j hij
  have hq := (quadraticsDescend_iff K cl L S ρ ht hr).mp hd i j hij
  have hc := cubic_vanishes_of_no_minus cl K L S D hm hij
  rw [edge_reconstruction K hij, map_smul, map_add, hq, hc, add_zero, smul_zero]

end HodgeConjecture.ToricSupportedComparison

namespace HodgeConjecture.GeometricHodge

open AlgebraicGeometry CategoryTheory CollisionFoundations SplitChowCorrespondence
open SplitResidualObstruction ToricResidualExclusion ToricSupportedComparison

/-- Transport on a connected source suffices if every unordered pair
stabilizer fixes at most one sheet. Coverage still concerns the specified
cycle map and the same comparison. -/
theorem at_of_pair_stabilizers {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)} {d p : ℕ}
    [SmoothOfRelativeDimension d f] [IsNoetherian X] [LocallyOfFiniteType f]
    (cl : Chow f d p →ₗ[ℚ] Betti f p)
    (K : Type) [Field K] {I G : Type} [Fintype I] [DecidableEq I] [Group G]
    (ρ : G →* Equiv.Perm I) (L : EndAlgebra K I →ₗ[ℚ] Betti f p)
    {Y : Scheme.{0}} [ConnectedSpace Y] (S : ToricResidualExclusion.Support K cl L Y)
    (hc : Covers K cl L (hodgeClasses f d p)) (ht : SmallPairFixedSets ρ)
    (hq : RelabelsQuadratics K cl L S ρ)
    (hs : RelabelsProbe K cl L S ρ (SplitResidualProbes.cubic K)) :
    At f d p cl :=
  at_of_offDiagonal_vanishing cl K L hc
    (vanishes_of_pair_stabilizers K cl L S ρ ht hq hs)

/-- Conditional bridge for the full Galois sheet set G/U. The irreducible
test scheme Y is independent of the finite split scheme of labels. -/
theorem at_of_galois_sheets {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)} {d p k : ℕ}
    [SmoothOfRelativeDimension d f] [IsNoetherian X] [LocallyOfFiniteType f]
    (cl : Chow f d p →ₗ[ℚ] Betti f p)
    (K : Type) [Field K] {G : Type} [Group G] (U : Subgroup G)
    [Fintype (GaloisSheets U)] [DecidableEq (GaloisSheets U)]
    (L : EndAlgebra K (GaloisSheets U) →ₗ[ℚ] Betti f p)
    {Y : Scheme.{0}} [IrreducibleSpace Y] (S : ToricResidualExclusion.Support K cl L Y)
    (D : Comparison K cl L S (k + 1)) (hc : Covers K cl L (hodgeClasses f d p))
    (hr : RelabelsQuadratics K cl L S (sheetPerm U))
    (hd : QuadraticsDescend K cl L (sheetPerm U))
    (hm : OnOpposites (I := GaloisSheets U) fun F ↦ supportedMinus F (k + 1) = ⊥) :
    At f d p cl :=
  at_of_offDiagonal_vanishing cl K L hc
    (vanishes_of_sheet_descent K cl L S D (sheetPerm U) (sheetPerm_transitive U) hr hd hm)

end HodgeConjecture.GeometricHodge
