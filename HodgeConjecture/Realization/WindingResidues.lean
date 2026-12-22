module

public import HodgeConjecture.Realization.LocalCycleClass
public import HodgeConjecture.Realization.Betti.PieceResidue
public import HodgeConjecture.Realization.Betti.WindingProduct

@[expose] public section

/-!
# From a unit times a power to the Chow relation in Betti degree two

On each separated piece the nonvanishing unit extends over the support.
Its connecting class vanishes, so the integral exponent is exactly the
coefficient of the oriented local class. A common function off the whole
divisor then supplies the complement class required by descent.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture

open CategoryTheory

namespace SingularSupports

open SingularMayerVietoris PuncturedComplexCircle

theorem windingClass_comp {T S : TopCat.{0}} (g : T ⟶ S) (f : S ⟶ TopCat.of Plane) :
    windingClass (g ≫ f) = SingularCochains.cohomologyPullback g 1 (windingClass f) := by
  unfold windingClass
  rw [Category.assoc, SingularCochains.cohomologyPullback_comp]
  rfl

variable (X : Type) [TopologicalSpace X] (F : Set X)
  (f : TopCat.of ↥(Fᶜ) ⟶ TopCat.of Plane) (a : ℤ) (z : Supported X F 2)

/-- The local equation is required only on a punctured neighborhood.
The unit is defined on the entire neighborhood. The second equality
fixes the orientation on this piece, independently of the exponent. -/
def HasLocalPower (hF : IsClosed F) : Prop :=
  ∃ (U : Set X) (hU : IsOpen U) (hFU : F ⊆ U)
    (u : TopCat.of U ⟶ TopCat.of Plane)
    (t : TopCat.of ↥(U ∩ Fᶜ) ⟶ TopCat.of Plane),
    (∀ x, ((intersectionToRight (space X) U Fᶜ ≫ f) x).val =
      ((intersectionToLeft (space X) U Fᶜ ≫ u) x).val * (t x).val ^ a) ∧
    windingBoundary X F U hF hU hFU t = z

theorem residue_of_localPower (hF : IsClosed F) (h : HasLocalPower X F f a z hF) :
    residue X F 1 (windingClass f) = (a : ℚ) • z := by
  obtain ⟨U, hU, hFU, u, t, he, rfl⟩ := h
  have hw := windingClass_mul_zpow t (intersectionToLeft (space X) U Fᶜ ≫ u)
    (intersectionToRight (space X) U Fᶜ ≫ f) a he
  rw [windingClass_comp, windingClass_comp] at hw
  change RelativeCochains.connecting (boundary X F) 1
    ((chartCohomologyIso (space X) Fᶜ 1).inv (windingClass f)) = _
  rw [← puncturedBoundary_of_extension X F U hF hU hFU, hw, map_add, map_smul,
    puncturedBoundary_of_neighborhood_extension, zero_add]
  rfl

/-- In the standard complex normal coordinate this gives the signed
multiple of the positive Thom class for every integer order. -/
theorem residue_coordinate (f : TopCat.of Plane ⟶ TopCat.of Plane) (a : ℤ)
    (U : Set ℂ) (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (u : TopCat.of U ⟶ TopCat.of Plane)
    (he : ∀ x : ↥(U ∩ ({0} : Set ℂ)ᶜ),
      (f ⟨x.val, x.property.2⟩).val = (u ⟨x.val, x.property.1⟩).val * x.val ^ a) :
    residue ℂ {0} 1 (windingClass f) = (a : ℚ) • ComplexPointThom.thomClass :=
  residue_of_localPower ℂ {0} f a _ isClosed_singleton
    ⟨U, hU, Set.singleton_subset_iff.mpr h0, u,
      intersectionToRight (space ℂ) U ({0} : Set ℂ)ᶜ, he, windingBoundary_at_zero U hU h0⟩

end SingularSupports

namespace AmbientCycleClass

open AlgebraicGeometry SchemeCycles SingularSupports

variable {Y : Scheme.{0}} [IsNoetherian Y] (p : Y ⟶ Spec (.of ℂ))
  (δ : DimensionFunction Y) (n : ℤ) (τ : Representatives p δ n 2)

/-- For each actual principal divisor use one continuous nonvanishing
complex function on its complement. The exponents are the original
integer coefficients. No assertion about Betti classes of principal
divisors or their vanishing on the Chow quotient is assumed. -/
def HasLocalEquations : Prop :=
  ∀ d : PrincipalRelationData δ n,
    let c := divisor δ n d
    let A := carrier p δ n c
    let C := pointsOver p (crossings δ n c)
    ∃ f : TopCat.of ↥((cycleSupport p δ n c)ᶜ) ⟶ TopCat.of PuncturedComplexCircle.Plane,
      ∀ i : Term δ n c,
        HasLocalPower _ (pieceSupport _ A C i) (pieceComplementMap _ A C i ≫ f)
          ((principalRelation δ n d).val i.val.val)
          (piece _ A C 2 i (extension _ (Set.subset_iUnion A i) 2 (τ i.val.val i.val.property)))
          (isClosed_pieceSupport _ A C i (fun j ↦ isClosed_complexSupport p j.val.val))

theorem componentResidues_of_localEquations (h : HasLocalEquations p δ n τ) :
    HasComponentResidues p δ n 1 τ := by
  intro d
  obtain ⟨f, hf⟩ := h d
  refine ⟨windingClass f, ?_⟩
  intro i
  let A := carrier p δ n (divisor δ n d)
  let C := pointsOver p (crossings δ n (divisor δ n d))
  have he := piece_residue _ A C i 1 (windingClass f)
  rw [← windingClass_comp] at he
  exact he.trans (residue_of_localPower _ _ _ _ _ _ (hf i))

/-- The local unit and exponent calculation plus vanishing on the lower
locus give the actual map, including its support property. -/
def ofLocalEquations (hm : LowerVanishing p δ n 2) (h : HasLocalEquations p δ n τ) :
    RationalChowGroup δ n →ₗ[ℚ] SchemeBetti.Cohomology p 2 :=
  ofComponentResidues p δ n 1 τ hm (componentResidues_of_localEquations p δ n τ h)

theorem ofLocalEquations_fundamentalClass (hm : LowerVanishing p δ n 2)
    (h : HasLocalEquations p δ n τ) (W : IntegralClosedSubscheme Y) (hW : supportDegree δ W = n) :
    ofLocalEquations p δ n τ hm h (OpenCycleClass.fundamentalClass δ n W hW) =
      absolute p δ n 2 τ W hW :=
  ofResidues_fundamentalClass p δ n 1 τ
    ((hasComponentResidues_iff p δ n 1 τ hm).mp (componentResidues_of_localEquations p δ n τ h)) W hW

theorem ofLocalEquations_respectsSupports (hm : LowerVanishing p δ n 2)
    (h : HasLocalEquations p δ n τ) :
    OpenCycleClass.RespectsSupports p δ n 2 (ofLocalEquations p δ n τ hm h) :=
  ofComponentResidues_respectsSupports p δ n 1 τ hm _

end AmbientCycleClass

end HodgeConjecture

end
