module

public import HodgeConjecture.Geometry.QuadricVanishingSphere
import Mathlib.Tactic.FinCases

/-!
# Continuity in projective Segre coordinates

The standard representatives of points of the projective line jump at
infinity. In each affine chart we replace them by continuous representatives
differing by a nonzero scalar. A function invariant under scaling of the Segre
matrix therefore descends continuously, also in the presence of parameters.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.SegreContinuous

open Topology Matrix ProjectiveLineComplexPoints QuadricVanishingSphere

abbrev M := Matrix (Fin 2) (Fin 2) ℂ

private structure Chart where
  base : ℂ → Point
  lift : ℂ → Fin 2 → ℂ
  isOpen : IsOpenEmbedding base
  continuous : Continuous lift
  scaled (a : ℂ) : ∃ c : ℂ, c ≠ 0 ∧ lift a = c • representative (base a)

private def finiteChart : Chart where
  base := finite
  lift a := ![1, a]
  isOpen := isOpenEmbedding_finite
  continuous := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  scaled a := ⟨1, one_ne_zero, by simp⟩

private def reciprocalChart : Chart where
  base := reciprocal
  lift a := ![a, 1]
  isOpen := isOpenEmbedding_reciprocal
  continuous := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  scaled a := by
    by_cases h : a = 0
    · subst a
      exact ⟨1, one_ne_zero, by rw [show reciprocal 0 = infinity from rfl]; simp⟩
    · refine ⟨a, h, ?_⟩
      rw [reciprocal_eq_finite_inv a h, representative_finite]
      funext i
      fin_cases i <;> simp [h]

private theorem exists_chart (p : Point) : ∃ C : Chart, ∃ a : ℂ, C.base a = p := by
  rcases finite_or_infinity p with ⟨a, rfl⟩ | rfl
  · exact ⟨finiteChart, a, rfl⟩
  · exact ⟨reciprocalChart, 0, rfl⟩

private theorem scaled_segre (C D : Chart) (a b : ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ vecMulVec (C.lift a) (D.lift b) = c • segre (C.base a) (D.base b) := by
  obtain ⟨u, hu, h⟩ := C.scaled a
  obtain ⟨v, hv, k⟩ := D.scaled b
  exact ⟨u * v, mul_ne_zero hu hv, by
    rw [h, k, smul_vecMulVec, vecMulVec_smul, smul_smul, segre]⟩

variable {G T : Type*} [TopologicalSpace G] [TopologicalSpace T] {f : G → Point → M → T}

/-- Continuity along nonzero Segre representatives descends to both projective
factors. The parameter and the first projective coordinate may also enter
the function independently. -/
theorem descend
    (hf : ∀ g p q (c : ℂ), c ≠ 0 → f g p (c • segre p q) = f g p (segre p q))
    (hc : ∀ g p q (c : ℂ), c ≠ 0 →
      ContinuousAt (fun z : G × Point × M ↦ f z.1 z.2.1 z.2.2) (g, p, c • segre p q)) :
    Continuous (fun z : G × Point × Point ↦ f z.1 z.2.1 (segre z.2.1 z.2.2)) := by
  let F := fun z : G × Point × Point ↦ f z.1 z.2.1 (segre z.2.1 z.2.2)
  apply continuous_iff_continuousAt.mpr
  rintro ⟨g, p, q⟩
  obtain ⟨C, a, rfl⟩ := exists_chart p
  obtain ⟨D, b, rfl⟩ := exists_chart q
  let chart := Prod.map (id : G → G) (Prod.map C.base D.base)
  have hchart : IsOpenEmbedding chart :=
    IsOpenEmbedding.id.prodMap (C.isOpen.prodMap D.isOpen)
  apply (hchart.continuousAt_iff (g := F) (x := (g, a, b))).mp
  let lift : G × ℂ × ℂ → G × Point × M := fun x ↦
    (x.1, C.base x.2.1, vecMulVec (C.lift x.2.1) (D.lift x.2.2))
  have hlift : Continuous lift :=
    continuous_fst.prodMk ((C.isOpen.continuous.comp continuous_snd.fst).prodMk
      ((C.continuous.comp continuous_snd.fst).matrix_vecMulVec
        (D.continuous.comp continuous_snd.snd)))
  have he : F ∘ chart = (fun z : G × Point × M ↦ f z.1 z.2.1 z.2.2) ∘ lift := by
    funext z
    obtain ⟨x, u, v⟩ := z
    obtain ⟨c, h, e⟩ := scaled_segre C D u v
    change f x (C.base u) (segre (C.base u) (D.base v)) =
      f x (C.base u) (vecMulVec (C.lift u) (D.lift v))
    rw [e, hf _ _ _ c h]
  rw [he]
  refine ContinuousAt.comp ?_ hlift.continuousAt
  obtain ⟨c, h, e⟩ := scaled_segre C D a b
  dsimp only [lift]
  rw [e]
  exact hc _ _ _ c h

end HodgeConjecture.SegreContinuous

end
