module

public import HodgeConjecture.Geometry.QuadricFixedDiagonal
public import HodgeConjecture.Geometry.ProjectiveLineProductSections
public import HodgeConjecture.Realization.Etale.TateCohomology

/-!
# Fixed diagonal and signed rulings in étale cohomology

In H² with a single Tate twist, the signed difference of the two
ruling pullbacks vanishes on the fixed diagonal. On their sum it
generates the entire restriction kernel as the input varies. These
statements use neither a dimension computation nor a comparison axiom.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricEtale

open AlgebraicGeometry CategoryTheory EtaleTate QuadricFixedDiagonal

variable (ℓ : ℕ) [Fact ℓ.Prime]

abbrev Line := rational ℓ 2 (projectiveLine ℂ)
abbrev Surface := rational ℓ 2 (projectiveLineProduct ℂ)

def first : Line ℓ →ₗ[ℚ_[ℓ]] Surface ℓ := pull ℓ 2 (projectiveLineProductFst ℂ)
def second : Line ℓ →ₗ[ℚ_[ℓ]] Surface ℓ := pull ℓ 2 (projectiveLineProductSnd ℂ)
def restrict : Surface ℓ →ₗ[ℚ_[ℓ]] Line ℓ := pull ℓ 2 (diagonal ℂ)
def swap : Module.End ℚ_[ℓ] (Surface ℓ) := pull ℓ 2 (exchange ℂ).hom

/-- The difference of the two ruling classes with a common input. -/
def aVanishingCycle : Line ℓ →ₗ[ℚ_[ℓ]] Surface ℓ := second ℓ - first ℓ

def rulings : Submodule ℚ_[ℓ] (Surface ℓ) :=
  LinearMap.range (first ℓ) ⊔ LinearMap.range (second ℓ)

@[simp]
theorem restrict_first (a : Line ℓ) : restrict ℓ (first ℓ a) = a := by
  rw [restrict, first, pull_pull, diagonal_fst, pull_id, LinearMap.id_apply]

@[simp]
theorem restrict_second (a : Line ℓ) : restrict ℓ (second ℓ a) = a := by
  rw [restrict, second, pull_pull, diagonal_snd, pull_id, LinearMap.id_apply]

@[simp]
theorem swap_first (a : Line ℓ) : swap ℓ (first ℓ a) = second ℓ a := by
  rw [swap, first, pull_pull, exchange_fst, second]

@[simp]
theorem swap_second (a : Line ℓ) : swap ℓ (second ℓ a) = first ℓ a := by
  rw [swap, second, pull_pull, exchange_snd, first]

theorem involutive : Function.Involutive (swap ℓ) := by
  intro z
  rw [swap, pull_pull, exchange_comp, pull_id, LinearMap.id_apply]

@[simp]
theorem restrict_swap (z : Surface ℓ) : restrict ℓ (swap ℓ z) = restrict ℓ z := by
  rw [restrict, swap, pull_pull, diagonal_exchange]

theorem difference_first (a : Line ℓ) :
    (swap ℓ - 1) (first ℓ a) = aVanishingCycle ℓ a := by
  rw [LinearMap.sub_apply, Module.End.one_apply, swap_first]
  rfl

@[simp]
theorem restrict_aVanishingCycle (a : Line ℓ) :
    restrict ℓ (aVanishingCycle ℓ a) = 0 := by
  rw [aVanishingCycle, LinearMap.sub_apply, map_sub, restrict_second, restrict_first, sub_self]

theorem swap_aVanishingCycle (a : Line ℓ) :
    swap ℓ (aVanishingCycle ℓ a) = -aVanishingCycle ℓ a := by
  rw [aVanishingCycle, LinearMap.sub_apply, map_sub, swap_second, swap_first, neg_sub]

theorem image_le_kernel :
    LinearMap.range (swap ℓ - 1) ≤ LinearMap.ker (restrict ℓ) := by
  rintro _ ⟨z,rfl⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, map_sub, restrict_swap, sub_self]

theorem signed_le_image :
    LinearMap.range (aVanishingCycle ℓ) ≤ LinearMap.range (swap ℓ - 1) := by
  rintro _ ⟨a,rfl⟩
  exact ⟨first ℓ a, difference_first ℓ a⟩

/-- Exact even before computing H² of the product. -/
theorem ruling_kernel :
    LinearMap.ker (restrict ℓ) ⊓ rulings ℓ = LinearMap.range (aVanishingCycle ℓ) := by
  ext z
  rw [Submodule.mem_inf, LinearMap.mem_ker, rulings, Submodule.mem_sup]
  constructor
  · rintro ⟨hz, _, ⟨a,rfl⟩, _, ⟨b,rfl⟩, rfl⟩
    rw [map_add, restrict_first, restrict_second] at hz
    refine ⟨b, ?_⟩
    rw [aVanishingCycle, LinearMap.sub_apply, eq_neg_of_add_eq_zero_left hz, map_neg,
      sub_eq_add_neg, add_comm]
  · rintro ⟨a,rfl⟩
    exact ⟨restrict_aVanishingCycle ℓ a, first ℓ (-a), ⟨_, rfl⟩, second ℓ a, ⟨_, rfl⟩,
      by rw [map_neg, aVanishingCycle, LinearMap.sub_apply, sub_eq_add_neg, add_comm]⟩

/-- The only classes on the line whose two pullbacks agree come from the point. -/
theorem signed_kernel :
    LinearMap.ker (aVanishingCycle ℓ) =
      LinearMap.range (pull ℓ 2 (projectiveLine ℂ ↘ Spec (.of ℂ))) := by
  ext a
  rw [LinearMap.mem_ker, aVanishingCycle, LinearMap.sub_apply, sub_eq_zero]
  constructor
  · intro h
    refine ⟨pull ℓ 2 (projectiveLineZeroSection ℂ) a, ?_⟩
    have he := congrArg (pull ℓ 2 (projectiveLineProductZeroFirst ℂ)) h
    rw [second, first, pull_pull, pull_pull, projectiveLineProductZeroFirst_snd,
      projectiveLineProductZeroFirst_fst, pull_id, LinearMap.id_apply] at he
    rw [pull_pull]
    exact he.symm
  · rintro ⟨b,rfl⟩
    rw [first, second, pull_pull, pull_pull, projectiveLineProductSnd_comp_structureMorphism,
      projectiveLineProductFst_comp_structureMorphism]

/-- Even without a dimension calculation, the only possible obstruction
to equality is an invariant class restricting to zero. -/
theorem image_eq_kernel_iff :
    LinearMap.range (swap ℓ - 1) = LinearMap.ker (restrict ℓ) ↔
      ∀ z : Surface ℓ, swap ℓ z = z → restrict ℓ z = 0 → z = 0 := by
  have htwo : (2 : ℚ_[ℓ]) ≠ 0 := two_ne_zero
  constructor
  · intro h z hs hz
    have hm : z ∈ LinearMap.range (swap ℓ - 1) := by
      rw [h, LinearMap.mem_ker]
      exact hz
    obtain ⟨w, rfl⟩ := hm
    have hneg : swap ℓ ((swap ℓ - 1) w) = -((swap ℓ - 1) w) := by
      rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, involutive ℓ w, neg_sub]
    exact (smul_eq_zero.mp (show (2 : ℚ_[ℓ]) • ((swap ℓ - 1) w) = 0 by
      rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp (hneg.symm.trans hs))).resolve_left htwo
  · intro h
    apply le_antisymm (image_le_kernel ℓ)
    intro z hz
    have ha := h (swap ℓ z + z) (by rw [map_add, involutive ℓ z, add_comm])
      (by rw [map_add, restrict_swap, LinearMap.mem_ker.mp hz, add_zero])
    have hd : (swap ℓ - 1) z = -((2 : ℚ_[ℓ]) • z) := by
      rw [LinearMap.sub_apply, Module.End.one_apply, eq_neg_of_add_eq_zero_left ha,
        two_smul, neg_add, sub_eq_add_neg]
    exact ⟨-((2 : ℚ_[ℓ])⁻¹ • z), by rw [map_neg, map_smul, hd, smul_neg, neg_neg,
      inv_smul_smul₀ htwo]⟩

/-- A choice of the first projection splits restriction on the entire group. -/
theorem kernel_eq_signed_iff :
    LinearMap.ker (restrict ℓ) = LinearMap.range (aVanishingCycle ℓ) ↔ rulings ℓ = ⊤ := by
  constructor
  · intro h
    have hk : LinearMap.ker (restrict ℓ) ≤ rulings ℓ := by
      have he := ruling_kernel ℓ
      rw [← h] at he
      exact inf_eq_left.mp he
    apply top_unique
    intro z _
    have hz : z - first ℓ (restrict ℓ z) ∈ rulings ℓ :=
      hk (by rw [LinearMap.mem_ker, map_sub, restrict_first, sub_self])
    have hf : first ℓ (restrict ℓ z) ∈ rulings ℓ :=
      (show LinearMap.range (first ℓ) ≤ rulings ℓ from le_sup_left) ⟨_,rfl⟩
    simpa only [sub_add_cancel] using (rulings ℓ).add_mem hz hf
  · intro h
    simpa only [h, inf_top_eq] using ruling_kernel ℓ

end HodgeConjecture.QuadricEtale
