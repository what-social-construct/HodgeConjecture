module

public import GaloisObstructionTheory.Hodge.Collision.ProjectorReadout

/-!
# Exclusion by a family of linear measurements

The subspace A can be the image of any proposed realization. The test
need only separate the residual part. If a symmetry acts irreducibly on
that part, a single nonzero reading and its translates suffice.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace HodgeConjecture.ResidualExclusion

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

def blind (P : Module.End k V) (L : V →ₗ[k] W) : Submodule k V :=
  LinearMap.range P ⊓ LinearMap.ker L

theorem separates_iff (P : Module.End k V) (L : V →ₗ[k] W) :
    blind P L = ⊥ ↔ ∀ x y, L (P x) = L (P y) → P x = P y := by
  constructor
  · intro h x y he
    have hm : P x - P y ∈ blind P L :=
      ⟨⟨x-y,map_sub P x y⟩, LinearMap.mem_ker.mpr (by rw [map_sub, he, sub_self])⟩
    rw [h, Submodule.mem_bot] at hm
    exact sub_eq_zero.mp hm
  · intro h
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨x,rfl⟩,hx⟩
    rw [Submodule.mem_bot]
    have e := h x 0 (by rw [map_zero, map_zero]; exact hx)
    rwa [map_zero] at e

/-- Every equal-output pair has difference in the discarded summand
exactly when no retained direction is invisible. -/
theorem equal_outputs (P : Module.End k V) (hp : IsIdempotentElem P) (L : V →ₗ[k] W) :
    blind P L = ⊥ ↔ ∀ x y, L (P x) = L (P y) ↔ y - x ∈ LinearMap.range (1-P) := by
  simp only [← ProjectorReadout.projector_eq_iff_sub_mem_complement P hp, separates_iff]
  exact ⟨fun h x y ↦ ⟨h x y, congrArg L⟩, fun h x y ↦ (h x y).mp⟩

/-- Matching readings only accounts for the quotient by the invisible
directions. This gives the exact remaining requirement on A. -/
theorem realization_iff (P : Module.End k V) (L : V →ₗ[k] W) (A : Submodule k V) :
    LinearMap.range P ≤ A ↔
      (LinearMap.range P).map L ≤ (LinearMap.range P ⊓ A).map L ∧ blind P L ≤ A := by
  constructor
  · intro h
    rw [inf_eq_left.mpr h]
    exact ⟨le_rfl, inf_le_left.trans h⟩
  · rintro ⟨lift,hidden⟩ x hx
    obtain ⟨y,⟨hy,ha⟩,e⟩ := lift (Submodule.mem_map_of_mem hx)
    have hs : x - y ∈ blind P L :=
      ⟨(LinearMap.range P).sub_mem hx hy, LinearMap.mem_ker.mpr (by rw [map_sub, e, sub_self])⟩
    simpa only [sub_add_cancel] using A.add_mem (hidden hs) ha

variable {G : Type*} [Monoid G]

/-- Record all translates of a measurement. No equivariance of L is assumed. -/
def orbit (S : G →* Module.End k V) (L : V →ₗ[k] W) : V →ₗ[k] (G → W) :=
  LinearMap.pi (fun g ↦ L.comp (S g))

theorem orbit_apply (S : G →* Module.End k V) (L : V →ₗ[k] W) (x : V) (g : G) :
    orbit S L x g = L (S g x) := rfl

theorem blind_stable (P : Module.End k V) (S : G →* Module.End k V)
    (hp : ∀ g x, S g (P x) = P (S g x)) (L : V →ₗ[k] W)
    (g : G) (x : V) (hx : x ∈ blind P (orbit S L)) : S g x ∈ blind P (orbit S L) := by
  obtain ⟨⟨y,rfl⟩,h⟩ := hx
  refine ⟨⟨S g y, (hp g y).symm⟩, LinearMap.mem_ker.mpr ?_⟩
  funext t
  have e := congrFun (LinearMap.mem_ker.mp h) (t*g)
  rw [orbit_apply, map_mul, Module.End.mul_apply] at e
  exact e

/-- Irreducibility is imposed only on the projected part of V. -/
theorem orbit_separates (P : Module.End k V) (S : G →* Module.End k V)
    (hp : ∀ g x, S g (P x) = P (S g x))
    (simple : ∀ B : Submodule k V, B ≤ LinearMap.range P →
      (∀ g x, x ∈ B → S g x ∈ B) → B = ⊥ ∨ B = LinearMap.range P)
    (L : V →ₗ[k] W) (x : V) (hx : L (P x) ≠ 0) :
    blind P (orbit S L) = ⊥ := by
  rcases simple _ inf_le_left (blind_stable P S hp L) with h | h
  · exact h
  · have hm : P x ∈ blind P (orbit S L) := by
      rw [blind, h]
      exact LinearMap.mem_range_self P x
    have e := congrFun (LinearMap.mem_ker.mp hm.2) 1
    rw [orbit_apply, map_one, Module.End.one_apply] at e
    exact (hx e).elim

end HodgeConjecture.ResidualExclusion

end
