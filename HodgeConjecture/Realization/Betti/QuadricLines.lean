module

public import HodgeConjecture.Realization.Betti.QuadricRulingHomology
public import HodgeConjecture.Realization.Betti.SingularContractible
public import HodgeConjecture.Realization.Betti.QuadricDescent

/-!
# The distinguished lines through P and their singular homology classes

In Segre coordinates the line indexed by s has second coordinate 1.
Changing the square root carries it to the line with first coordinate −1.
The two parametrizations push the normalized projective-line cycle to
the horizontal and vertical ruling cycles, respectively.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.QuadricLines

open CategoryTheory ProjectiveLineComplexPoints ProjectiveLineBettiCohomology
open ProjectiveLineProductBetti ProjectiveLineProductGraph
open ProjectiveLineProductFiberSupportedClass (firstMap secondMap)
open QuadricRulings QuadricVanishingSphere QuadricMonodromy QuadricRulingHomology
open SingularCochains SingularHomologyEvaluation

variable {s : ℂ} {v : Space} {x : ProductSpace}

/-- The tangent-section line indexed by s has fixed right Segre factor [1 : 1]. -/
theorem mem_line_iff (hx : Represents s v x) :
    v ∈ line s ↔ secondMap x = finite 1 := by
  obtain ⟨c, hc, he⟩ := hx
  rw [line_iff_right_factor, he, ← representative_finite 1]
  constructor
  · rintro ⟨a, ha⟩
    have hn : a ≠ 0 := by
      intro hz
      rw [hz, Matrix.zero_vecMulVec] at ha
      exact smul_ne_zero hc (segre_ne_zero _ _) ha
    obtain ⟨p, d, _, rfl⟩ := exists_smul_representative hn
    rw [Matrix.smul_vecMulVec] at ha
    exact (smul_segre_unique (r := p) (s := finite 1) hc ha).2
  · intro h
    refine ⟨c • representative (firstMap x), ?_⟩
    rw [h, Matrix.smul_vecMulVec, segre]

theorem J_one : J (finite 1) = finite (-1) := by
  rw [J_finite one_ne_zero, inv_one]

/-- The other root indexes the line with fixed left Segre factor [1 : −1]. -/
theorem mem_line_neg_iff (hx : Represents s v x) :
    v ∈ line (-s) ↔ firstMap x = finite (-1) := by
  have hy := (represents_neg_iff hx (monodromyMap x)).mpr rfl
  rw [mem_line_iff hy, second_monodromy, ← J_one]
  constructor
  · intro h
    rw [← h, J_involutive]
  · intro h
    rw [h, J_involutive]

def constMap (q : Point) : Line ⟶ Line := TopCat.ofHom ⟨fun _ ↦ q, continuous_const⟩

def horizontalMap : Line ⟶ ProductSpace := graph (constMap (finite 1))

def verticalMap : Line ⟶ ProductSpace := horizontalMap ≫ monodromyMap

theorem coordinates_horizontalMap (p : Point) :
    coordinates (horizontalMap p) = (p, finite 1) := coordinates.apply_symm_apply _

theorem coordinates_verticalMap (p : Point) :
    coordinates (verticalMap p) = (finite (-1), J p) := by
  have h := coordinates_horizontalMap p
  rw [coordinates_apply, Prod.mk.injEq] at h
  change coordinates (monodromyMap (horizontalMap p)) = _
  rw [coordinates_monodromy, h.1, h.2, J_one]

theorem mem_range_horizontalMap (x : ProductSpace) :
    x ∈ Set.range horizontalMap ↔ secondMap x = finite 1 := by
  constructor
  · rintro ⟨p, rfl⟩
    exact congrArg Prod.snd (coordinates_horizontalMap p)
  · intro h
    refine ⟨firstMap x, coordinates.injective ?_⟩
    rw [coordinates_horizontalMap, coordinates_apply x, h]

theorem mem_range_verticalMap (x : ProductSpace) :
    x ∈ Set.range verticalMap ↔ firstMap x = finite (-1) := by
  constructor
  · rintro ⟨p, rfl⟩
    exact congrArg Prod.fst (coordinates_verticalMap p)
  · intro h
    refine ⟨J (secondMap x), coordinates.injective ?_⟩
    rw [coordinates_verticalMap, J_involutive, coordinates_apply x, h]

theorem mem_line_iff_range (hx : Represents s v x) :
    v ∈ line s ↔ x ∈ Set.range horizontalMap :=
  (mem_line_iff hx).trans (mem_range_horizontalMap x).symm

theorem mem_line_neg_iff_range (hx : Represents s v x) :
    v ∈ line (-s) ↔ x ∈ Set.range verticalMap :=
  (mem_line_neg_iff hx).trans (mem_range_verticalMap x).symm

theorem horizontalMap_mem (p : Point) (hx : Represents s v (horizontalMap p)) :
    v ∈ line s := (mem_line_iff_range hx).mpr ⟨p, rfl⟩

theorem verticalMap_mem (p : Point) (hx : Represents s v (verticalMap p)) :
    v ∈ line (-s) := (mem_line_neg_iff_range hx).mpr ⟨p, rfl⟩

theorem degree_const (q : Point) : degree (constMap q) = 0 := by
  let a : Line ⟶ TopCat.of Unit := TopCat.ofHom ⟨fun _ ↦ (), continuous_const⟩
  let b : TopCat.of Unit ⟶ Line := TopCat.ofHom ⟨fun _ ↦ q, continuous_const⟩
  have h : constMap q = a ≫ b := rfl
  rw [degree, h, cohomologyPullback_comp, ModuleCat.comp_apply,
    SingularContractible.cohomology_eq_zero Unit 2 (by decide)
      (cohomologyPullback b 2 coverGenerator), map_zero, map_zero]

/-- Every constant graph represents the class of the second-coordinate-zero section. -/
theorem graphCycle_const (q : Point) : graphCycle (constMap q) = horizontal := by
  apply SingularHomologyEvaluation.ext
  intro z
  rw [evaluation_graphCycle, test_eq, degree_const, zero_mul, add_zero, evaluation_horizontal]

theorem push_horizontalMap : push horizontalMap 2 lineCycle = horizontal :=
  graphCycle_const (finite 1)

theorem push_monodromy_horizontal : push monodromyMap 2 horizontal = vertical := by
  rw [← rulings_second, ← rulings_swap, swap_second, rulings_first]

theorem push_verticalMap : push verticalMap 2 lineCycle = vertical := by
  apply SingularHomologyEvaluation.ext
  intro z
  rw [← natural, verticalMap, cohomologyPullback_comp, ModuleCat.comp_apply,
    natural, push_horizontalMap, natural, push_monodromy_horizontal]

end HodgeConjecture.QuadricLines

end
