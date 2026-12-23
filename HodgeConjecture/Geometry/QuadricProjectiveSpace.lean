module

public import HodgeConjecture.Geometry.QuadricRulings
import Mathlib.Tactic.Ring

/-!
# A Hausdorff model for projective points of the quadric pencil

Represent a line in ℂ⁴ by its Hermitian orthogonal projection, with the
topology of pointwise convergence on the ambient space of operators.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace HodgeConjecture.QuadricProjectiveSpace

open QuadricRulings
open scoped ComplexConjugate

abbrev Target := Space → Space

/-- The standard Hermitian form, linear in the second variable. -/
def pairing (v u : Space) : ℂ :=
  (u.1.1 * conj v.1.1 + u.1.2 * conj v.1.2) +
  (u.2.1 * conj v.2.1 + u.2.2 * conj v.2.2)

private theorem pairing_ne_zero {v : Space} (hv : v ≠ 0) : pairing v v ≠ 0 := by
  intro h
  simp only [pairing, Complex.mul_conj, ← Complex.ofReal_add, Complex.ofReal_eq_zero,
    add_eq_zero_iff_of_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)),
    add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _),
    Complex.normSq_eq_zero] at h
  exact hv (Prod.ext (Prod.ext h.1.1 h.1.2) (Prod.ext h.2.1 h.2.2))

/-- The rank-one projection onto the line through a nonzero vector v. -/
def proj (v : Space) : Target := fun u ↦ (pairing v u / pairing v v) • v

theorem continuousAt_proj {v : Space} (h : v ≠ 0) : ContinuousAt proj v := by
  apply continuousAt_pi.mpr
  intro u
  exact ((show ContinuousAt (fun x ↦ pairing x u) v by unfold pairing; fun_prop).div
    (show ContinuousAt (fun x ↦ pairing x x) v by unfold pairing; fun_prop)
    (pairing_ne_zero h)).smul continuousAt_id

theorem proj_eq_iff {v w : Space} (hv : v ≠ 0) (hw : w ≠ 0) :
    proj v = proj w ↔ ∃ c : ℂ, c ≠ 0 ∧ v = c • w := by
  constructor
  · intro h
    have he := congrFun h v
    unfold proj at he
    rw [div_self (pairing_ne_zero hv), one_smul] at he
    refine ⟨_, div_ne_zero ?_ (pairing_ne_zero hw), he⟩
    intro hz
    rw [hz, zero_div, zero_smul] at he
    exact hv he
  · rintro ⟨c, hc, rfl⟩
    have hc' : conj c ≠ 0 := by simpa using hc
    have left (u : Space) : pairing (c • w) u = conj c * pairing w u := by
      simp only [pairing, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul]
      ring
    have right : pairing w (c • w) = c * pairing w w := by
      simp only [pairing, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    funext u
    unfold proj
    rw [left, left, right, mul_div_mul_left _ _ hc', smul_smul,
      div_mul_eq_mul_div, mul_comm (pairing w u) c, mul_div_mul_left _ _ hc]

end HodgeConjecture.QuadricProjectiveSpace

end
