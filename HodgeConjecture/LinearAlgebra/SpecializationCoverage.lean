module

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Detecting coverage by specialization kernels

The subspace B may be a small supply of known classes. The functionals
which factor through every specialization detect exactly what the sum
of the vanishing spaces misses. No finite-dimensionality is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.SpecializationCoverage

open LinearMap

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {B E : Submodule K V}

/-- For a single map, only the surviving images must be matched. -/
theorem cover_iff_map_le (s : V →ₗ[K] W) :
    E ≤ B ⊔ ker s ↔ E.map s ≤ B.map s := by
  rw [Submodule.map_le_iff_le_comap, Submodule.comap_map_eq]

variable {ι : Type*} {F : ι → Type*} [∀ i, AddCommGroup (F i)] [∀ i, Module K (F i)]

/-- The annihilator of the sum is the intersection of all dual images. -/
theorem cover_iff_dual (S : ∀ i, V →ₗ[K] F i) :
    E ≤ B ⊔ ⨆ i, ker (S i) ↔
      B.dualAnnihilator ⊓ (⨅ i, range (S i).dualMap) ≤ E.dualAnnihilator := by
  rw [← Subspace.dualAnnihilator_le_dualAnnihilator_iff,
    Submodule.dualAnnihilator_sup_eq, Submodule.dualAnnihilator_iSup_eq]
  simp only [range_dualMap_eq_dualAnnihilator_ker]

/-- A single functional must descend along every map, with possibly
different witnesses on the special fibers. -/
theorem cover_iff_common_descent (S : ∀ i, V →ₗ[K] F i) :
    E ≤ B ⊔ ⨆ i, ker (S i) ↔
      ∀ φ : Module.Dual K V, (∀ i, ∃ ψ : Module.Dual K (F i), ψ.comp (S i) = φ) →
        (∀ x ∈ B, φ x = 0) → ∀ x ∈ E, φ x = 0 := by
  rw [cover_iff_dual]
  constructor
  · intro h φ hd hb
    exact (Submodule.mem_dualAnnihilator φ).mp
      (h ⟨(Submodule.mem_dualAnnihilator φ).mpr hb, (Submodule.mem_iInf _).mpr hd⟩)
  · intro h φ hφ
    exact (Submodule.mem_dualAnnihilator φ).mpr
      (h φ ((Submodule.mem_iInf _).mp hφ.2) ((Submodule.mem_dualAnnihilator φ).mp hφ.1))

/-- A sufficient symmetry test. Each specialization need only be
invariant under its own operator. No averaging hypothesis is needed. -/
theorem cover_of_invariant_tests (S : ∀ i, V →ₗ[K] F i) (T : ι → Module.End K V)
    (hs : ∀ i x, S i (T i x) = S i x)
    (hfix : ∀ φ : Module.Dual K V, (∀ i, φ.comp (T i) = φ) →
      (∀ x ∈ B, φ x = 0) → ∀ x ∈ E, φ x = 0) :
    E ≤ B ⊔ ⨆ i, ker (S i) := by
  apply (cover_iff_common_descent S).mpr
  intro φ hd
  apply hfix φ
  intro i
  obtain ⟨ψ, rfl⟩ := hd i
  exact LinearMap.ext fun x ↦ congrArg ψ (hs i x)

end HodgeConjecture.SpecializationCoverage
