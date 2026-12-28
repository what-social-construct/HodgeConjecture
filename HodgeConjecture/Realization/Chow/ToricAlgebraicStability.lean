module

public import HodgeConjecture.Realization.Chow.ToricReadingDescent
public import HodgeConjecture.Realization.Chow.SplitResidualObstruction
import Mathlib.Tactic.Abel

/-!
# Algebraic stability and actions on representatives

A matched pair consists of a selected input x and a representative z
with cl z = L x. Transport retaining x requires stability of the
algebraic preimage. Linear transport of z alone requires stability
of the comparison kernel as well.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ToricTransport

open SplitChowCorrespondence SplitResidualProbes SplitChowTranspose SplitDiagonalAction
open RestrictedVariations SplitResidualObstruction

universe u

variable (K : Type u) [Field K] {I : Type u} [Fintype I] [DecidableEq I]
    (U : Submodule ℚ (EndAlgebra K I))
    {Z H : Type*} [AddCommGroup Z] [Module ℚ Z] [AddCommGroup H] [Module ℚ H]
    (cl : Z →ₗ[ℚ] H) (L : EndAlgebra K I →ₗ[ℚ] H)

local notation "V" => U ⊓ Submodule.comap L (LinearMap.range cl)

def flipMap (t : I) : Module.End ℚ (EndAlgebra K I) :=
  (conjugate K (SplitDiagonalAction.flip t)).toLinearEquiv.toLinearMap

/-- These squares are required only on matched pairs. -/
def Compatible (F : I → Module.End ℚ Z) (T : Module.End ℚ Z) : Prop :=
  ∀ x ∈ U, ∀ z, cl z = L x →
    (∀ t, cl (F t z) = L (flipMap K t x)) ∧ cl (T z) = L (reverseMap K x)

/-- A sufficient test with independently specified actions on H. -/
theorem compatible_of_squares {F : I → Module.End ℚ Z} {T : Module.End ℚ Z}
    (G : I → Module.End ℚ H) (S : Module.End ℚ H)
    (hf : ∀ t z, cl (F t z) = G t (cl z)) (ht : ∀ z, cl (T z) = S (cl z))
    (hg : ∀ t, ∀ x ∈ U, G t (L x) = L (flipMap K t x))
    (hs : ∀ x ∈ U, S (L x) = L (reverseMap K x)) :
    Compatible K U cl L F T := by
  intro x hx z hz
  exact ⟨fun t ↦ by rw [hf, hz, hg t x hx], by rw [ht, hz, hs x hx]⟩

/-- A section on the image of cl, extended linearly. -/
def sectionMap : H →ₗ[ℚ] Z := (exists_section cl ⊤).choose

theorem sectionMap_apply {h : H} (hh : h ∈ LinearMap.range cl) :
    cl (sectionMap cl h) = h := by
  obtain ⟨z,rfl⟩ := hh
  exact ((exists_section cl ⊤).choose_spec z (by trivial)).2

/-- Conjugate the action on x by the change of coordinates
(x,z) ↦ (x,z − s(Lx)). Products and identities hold on the whole
product space, without injectivity or stability. -/
def move (s : H →ₗ[ℚ] Z) :
    Module.End ℚ (EndAlgebra K I) →* Module.End ℚ (EndAlgebra K I × Z) where
  toFun g :=
    let p := LinearMap.fst ℚ (EndAlgebra K I) Z
    (g.comp p).prod (LinearMap.snd ℚ (EndAlgebra K I) Z +
      s.comp (L.comp (g.comp p) - L.comp p))
  map_one' := by
    apply LinearMap.ext
    rintro ⟨x,z⟩
    change (x,z + s (L x - L x)) = (x,z)
    rw [sub_self, map_zero, add_zero]
  map_mul' g f := by
    apply LinearMap.ext
    rintro ⟨x,z⟩
    change (g (f x),z + s (L (g (f x)) - L x)) =
      (g (f x),z + s (L (f x) - L x) + s (L (g (f x)) - L (f x)))
    rw [add_assoc, ← map_add]
    congr 3
    abel

theorem move_apply (s : H →ₗ[ℚ] Z) (g : Module.End ℚ (EndAlgebra K I))
    (x : EndAlgebra K I) (z : Z) :
    move K L s g (x,z) = (g x,z + s (L (g x) - L x)) := rfl

/-- The same transport descends along any quotient by using the image
of the chosen section. In particular this works for rational equivalence. -/
theorem move_natural {W : Type*} [AddCommGroup W] [Module ℚ W]
    (q : Z →ₗ[ℚ] W) (s : H →ₗ[ℚ] Z) (g : Module.End ℚ (EndAlgebra K I))
    (x : EndAlgebra K I) (z : Z) :
    Prod.map id q (move K L s g (x,z)) = move K L (q.comp s) g (x,q z) := by
  simp only [move_apply, Prod.map_apply, id_eq, map_add, LinearMap.comp_apply]

variable (hu : U ≤ residual K I) (hs : Stable K U)

include hs

/-- Exact criterion for transporting matched pairs. The choice of
section does not require a surjective cl. -/
theorem stable_iff_move :
    Stable K V ↔ ∀ x ∈ U, ∀ z, cl z = L x →
      (∀ t, cl (move K L (sectionMap cl) (flipMap K t) (x,z)).2 = L (flipMap K t x)) ∧
      cl (move K L (sectionMap cl) (reverseMap K) (x,z)).2 = L (reverseMap K x) := by
  constructor
  · intro hv x hx z hz
    have h : x ∈ V := ⟨hx, z, hz⟩
    have aux (g : Module.End ℚ (EndAlgebra K I)) (hg : g x ∈ V) :
        cl (move K L (sectionMap cl) g (x,z)).2 = L (g x) := by
      have hm := (LinearMap.range cl).sub_mem
        (show L (g x) ∈ LinearMap.range cl from hg.2) ⟨z,hz⟩
      change cl (z + sectionMap cl (L (g x) - L x)) = _
      rw [map_add, hz, sectionMap_apply cl hm, add_sub_cancel]
    exact ⟨fun t ↦ aux _ (hv.1 t x h), aux _ (hv.2 x h)⟩
  · intro h
    constructor
    · rintro t x ⟨hx,z,hz⟩
      exact ⟨hs.1 t x hx, _, (h x hx z hz).1 t⟩
    · rintro x ⟨hx,z,hz⟩
      exact ⟨hs.2 x hx, _, (h x hx z hz).2⟩

theorem stable_of_compatible {F : I → Module.End ℚ Z} {T : Module.End ℚ Z}
    (h : Compatible K U cl L F T) :
    Stable K V := by
  constructor
  · rintro t x ⟨hx,z,hz⟩
    exact ⟨hs.1 t x hx, F t z, (h x hx z hz).1 t⟩
  · rintro x ⟨hx,z,hz⟩
    exact ⟨hs.2 x hx, T z, (h x hx z hz).2⟩

include hu in
/-- Algebraic stability is exactly the descent of all generators to
the obstruction image. The maps away from that image are arbitrary. -/
theorem stable_iff_obstruction :
    Stable K V ↔
      ∃ (F : I → Module.End ℚ (H ⧸ LinearMap.range cl))
        (T : Module.End ℚ (H ⧸ LinearMap.range cl)),
        (∀ t, ∀ x ∈ U, F t (obstruction K cl L x) = obstruction K cl L (flipMap K t x)) ∧
        ∀ x ∈ U, T (obstruction K cl L x) = obstruction K cl L (reverseMap K x) := by
  have he : Submodule.comap L (LinearMap.range cl) = LinearMap.ker (obstruction K cl L) := by
    ext x
    rw [Submodule.mem_comap, LinearMap.mem_ker, obstruction_eq_zero_iff]
    rfl
  rw [he]
  exact ToricDetection.stable_kernel_iff K U (obstruction K cl L) hu hs

include hu in
/-- Discarding the split input requires the smaller kernel to be stable
as well. This characterizes linear lifts, without claiming geometric
naturality for the choice of section. -/
theorem exists_compatible_iff :
    (∃ F T, Compatible K U cl L F T) ↔ Stable K (U ⊓ LinearMap.ker L) ∧ Stable K V := by
  constructor
  · rintro ⟨F,T,h⟩
    refine ⟨?_, stable_of_compatible K U cl L hs h⟩
    constructor
    · rintro t x ⟨hx,hz⟩
      have he := (h x hx 0 ((map_zero cl).trans (LinearMap.mem_ker.mp hz).symm)).1 t
      rw [map_zero, map_zero] at he
      exact ⟨hs.1 t x hx, he.symm⟩
    · rintro x ⟨hx,hz⟩
      have he := (h x hx 0 ((map_zero cl).trans (LinearMap.mem_ker.mp hz).symm)).2
      rw [map_zero, map_zero] at he
      exact ⟨hs.2 x hx, he.symm⟩
  · rintro ⟨hn,hv⟩
    obtain ⟨G,S,hG,hS⟩ := (ToricDetection.stable_kernel_iff K U L hu hs).mp hn
    let lift (g : Module.End ℚ H) := (sectionMap cl).comp (g.comp cl)
    refine ⟨fun t ↦ lift (G t), lift S, ?_⟩
    intro x hx z hz
    have h : x ∈ V := ⟨hx,z,hz⟩
    constructor
    · intro t
      change cl (sectionMap cl (G t (cl z))) = _
      rw [hz, hG t x hx]
      exact sectionMap_apply cl (hv.1 t x h).2
    · change cl (sectionMap cl (S (cl z))) = _
      rw [hz, hS x hx]
      exact sectionMap_apply cl (hv.2 x h).2

end HodgeConjecture.ToricTransport
