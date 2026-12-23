module

public import HodgeConjecture.Realization.Betti.QuadricCone

/-!
# Projective transport around the puncture of the quadric pencil

A nonzero square root identifies the product of projective lines with
the smooth projective fiber by the inverse matrix change of coordinates.
The charts vary continuously with the root. Along a positive turn the
root changes sign, so the return map in the initial chart is the actual
map on the Segre product used to compute monodromy.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.QuadricTransport

open ProjectiveLineComplexPoints ProjectiveLineProductBetti
open ProjectiveLineProductFiberSupportedClass (firstMap secondMap)
open QuadricRulings QuadricVanishingSphere QuadricProjectiveSpace QuadricMonodromy
open QuadricCone (Fiber)
open SegreContinuous (M)

abbrev Root := {s : ℂ // s ≠ 0}

/-- Homogeneous coordinates of the smooth Segre chart. -/
def vector (s : ℂ) (hs : s ≠ 0) (x : ProductSpace) : Space :=
  (matrixEquiv s hs).symm (segre (firstMap x) (secondMap x))

theorem vector_represents (s : ℂ) (hs : s ≠ 0) (x : ProductSpace) :
    Represents s (vector s hs x) x :=
  ⟨1, one_ne_zero, by rw [one_smul]; exact (matrixEquiv s hs).apply_symm_apply _⟩

theorem vector_ne_zero (s : ℂ) (hs : s ≠ 0) (x : ProductSpace) :
    vector s hs x ≠ 0 :=
  ((vector_represents s hs x).nonzero_quadric hs).2

/-- This also characterizes the chart independently of the chosen representatives. -/
theorem represents_iff {v : Space} (hv : v ≠ 0) (s : ℂ) (hs : s ≠ 0) (x : ProductSpace) :
    Represents s v x ↔ proj v = proj (vector s hs x) := by
  rw [proj_eq_iff hv (vector_ne_zero s hs x), Represents]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  change (matrixEquiv s hs) v = c • segre (firstMap x) (secondMap x) ↔
    v = c • (matrixEquiv s hs).symm (segre (firstMap x) (secondMap x))
  rw [← map_smul, LinearEquiv.eq_symm_apply]

private theorem continuous_inverse :
    Continuous (fun z : Root × M ↦ (matrixEquiv z.1.val z.1.prop).symm z.2) := by
  have hm : Continuous (fun z : Root × M ↦ z.2) := continuous_snd
  have hd : Continuous (fun z : Root × M ↦ 2 * z.1.val) :=
    continuous_const.mul (continuous_subtype_val.comp continuous_fst)
  exact (((hm.matrix_elem 0 1).add (hm.matrix_elem 1 0)).div_const 2).prodMk
    ((continuous_const.mul ((hm.matrix_elem 0 1).sub (hm.matrix_elem 1 0))).div_const 2)
    |>.prodMk ((((hm.matrix_elem 0 0).sub (hm.matrix_elem 1 1)).div_const 2).prodMk
      (((hm.matrix_elem 0 0).add (hm.matrix_elem 1 1)).div₀ hd
        (fun z ↦ mul_ne_zero two_ne_zero z.1.prop)))

private theorem continuous_segre :
    Continuous (fun z : Root × Point × Point ↦
      proj ((matrixEquiv z.1.val z.1.prop).symm (segre z.2.1 z.2.2))) := by
  have hn (s : Root) (p q : Point) (c : ℂ) (hc : c ≠ 0) :
      (matrixEquiv s.val s.prop).symm (c • segre p q) ≠ 0 :=
    (matrixEquiv s.val s.prop).symm.map_ne_zero_iff.mpr
      (smul_ne_zero hc (segre_ne_zero p q))
  apply SegreContinuous.descend (f := fun (s : Root) _ m ↦ proj ((matrixEquiv s.val s.prop).symm m))
  · intro s p q c hc
    exact (proj_eq_iff (hn s p q c hc)
      ((matrixEquiv s.val s.prop).symm.map_ne_zero_iff.mpr (segre_ne_zero p q))).mpr
      ⟨c, hc, map_smul _ _ _⟩
  · intro s p q c hc
    exact ContinuousAt.comp
      (f := fun z : Root × Point × M ↦ (matrixEquiv z.1.val z.1.prop).symm z.2.2)
      (g := proj) (x := (s, p, c • segre p q)) (continuousAt_proj (hn s p q c hc))
      (continuous_inverse.comp (continuous_fst.prodMk continuous_snd.snd)).continuousAt

private theorem continuous_in_coordinates (f : Root → Point → Point → Target)
    (hf : Continuous (fun z : Root × Point × Point ↦ f z.1 z.2.1 z.2.2)) :
    Continuous (fun z : Root × ProductSpace ↦ f z.1 (firstMap z.2) (secondMap z.2)) :=
  hf.comp (continuous_id.prodMap (firstMap.hom.continuous.prodMk secondMap.hom.continuous))

theorem continuous_proj_vector :
    Continuous (fun z : Root × ProductSpace ↦ proj (vector z.1.val z.1.prop z.2)) :=
  continuous_in_coordinates (fun s p q ↦ proj ((matrixEquiv s.val s.prop).symm (segre p q)))
    continuous_segre

def chartMap (s : ℂ) (hs : s ≠ 0) (x : ProductSpace) : Fiber (s ^ 2) :=
  ⟨proj (vector s hs x),
    ⟨_, ((vector_represents s hs x).nonzero_quadric hs).1, vector_ne_zero s hs x, rfl⟩⟩

theorem chartMap_bijective (s : ℂ) (hs : s ≠ 0) : Function.Bijective (chartMap s hs) := by
  constructor
  · intro x y h
    have hx := vector_represents s hs x
    have hv := hx.nonzero_quadric hs
    have hy := (represents_iff hv.2 s hs y).mpr (congrArg Subtype.val h)
    exact (existsUnique_represents hs hv.1 hv.2).unique hx hy
  · rintro ⟨_, v, hv, hn, rfl⟩
    obtain ⟨x, hx, _⟩ := existsUnique_represents hs hv hn
    exact ⟨x, Subtype.ext ((represents_iff hn s hs x).mp hx).symm⟩

private theorem continuous_with_parameters {X : Type*} [TopologicalSpace X]
    (f : Root → ProductSpace → Target) (hf : Continuous (fun z : Root × ProductSpace ↦ f z.1 z.2))
    (s : X → Root) (x : X → ProductSpace) (hs : Continuous s) (hx : Continuous x) :
    Continuous (fun z ↦ f (s z) (x z)) :=
  hf.comp (hs.prodMk hx)

theorem continuous_chartMap (s : ℂ) (hs : s ≠ 0) : Continuous (chartMap s hs) := by
  have h : Continuous (fun x : ProductSpace ↦ proj (vector s hs x)) :=
    continuous_with_parameters (fun r x ↦ proj (vector r.val r.prop x)) continuous_proj_vector
      (fun _ ↦ ⟨s, hs⟩) id continuous_const continuous_id
  exact h.subtype_mk _

/-- The projective Segre parametrization for a nonzero choice of root. -/
def chart (s : ℂ) (hs : s ≠ 0) : ProductSpace ≃ₜ Fiber (s ^ 2) := by
  letI : CompactSpace ProductSpace := coordinates.symm.compactSpace
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (chartMap s hs) (chartMap_bijective s hs)) (continuous_chartMap s hs)

theorem chart_val (s : ℂ) (hs : s ≠ 0) (x : ProductSpace) :
    (chart s hs x).val = proj ((matrixEquiv s hs).symm (segre (firstMap x) (secondMap x))) := rfl

theorem continuous_chart :
    Continuous (fun z : Root × ProductSpace ↦ (chart z.1.val z.1.prop z.2).val) :=
  continuous_proj_vector

/-- The two trivializations of the same smooth quadric differ by monodromy. -/
theorem chart_neg (s : ℂ) (hs : s ≠ 0) (x : ProductSpace) :
    (chart (-s) (neg_ne_zero.mpr hs) x).val = (chart s hs (monodromyMap x)).val := by
  have h := vector_represents s hs (monodromyMap x)
  have h' := (represents_neg_iff h x).mpr (monodromyMap_involutive x).symm
  exact ((represents_iff (vector_ne_zero s hs (monodromyMap x)) (-s)
    (neg_ne_zero.mpr hs) x).mp h').symm

theorem root_ne_zero {f : ℝ → ℂ}
    (hsq : ∀ u ∈ Set.Icc (0 : ℝ) 1, f u ^ 2 = loop u) (u : unitInterval) :
    f u ≠ 0 := by
  intro h
  exact loop_ne_zero u (by rw [← hsq u u.prop, h, zero_pow (by decide : 2 ≠ 0)])

/-- Any continuous choice of square root along one turn gives the same return map. -/
theorem chart_endpoint {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hsq : ∀ u ∈ Set.Icc (0 : ℝ) 1, f u ^ 2 = loop u) (x : ProductSpace) :
    (chart (f 1) (root_ne_zero hsq 1) x).val =
    (chart (f 0) (root_ne_zero hsq 0) (monodromyMap x)).val := by
  have aux (s : ℂ) (hs : s ≠ 0) (he : s = -f 0) :
      (chart s hs x).val = (chart (f 0) (root_ne_zero hsq 0) (monodromyMap x)).val := by
    subst s
    exact chart_neg _ _ _
  exact aux _ _ (lift_endpoint hf hsq)

/-- Smooth projective fibers along the positive circle, using the upper semicircle lift. -/
def loopChart (u : ℝ) : ProductSpace ≃ₜ Fiber (loop u) :=
  (chart (lift u) (lift_ne_zero u)).trans (Homeomorph.setCongr (by rw [lift_sq]))

@[simp] theorem loopChart_val (u : ℝ) (x : ProductSpace) :
    (loopChart u x).val = (chart (lift u) (lift_ne_zero u) x).val := rfl

theorem continuous_loopChart :
    Continuous (fun z : ℝ × ProductSpace ↦ (loopChart z.1 z.2).val) :=
  continuous_with_parameters (fun s x ↦ (chart s.val s.prop x).val) continuous_chart
    (fun z : ℝ × ProductSpace ↦ ⟨lift z.1, lift_ne_zero z.1⟩) Prod.snd
    ((continuous_lift.comp continuous_fst).subtype_mk _) continuous_snd

theorem loopChart_endpoint (x : ProductSpace) :
    (loopChart 1 x).val = (loopChart 0 (monodromyMap x)).val :=
  chart_endpoint continuous_lift.continuousOn (fun u _ ↦ lift_sq u) x

end HodgeConjecture.QuadricTransport

end
