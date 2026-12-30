module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Compatible families of ℓ-power torsion groups

The scalar action on stage n factors through reduction modulo ℓ^n.
Compatibility of the reductions makes the inverse limit a module over
the ℓ-adic integers, functorially in the tower.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleAdic

open CategoryTheory

/-- The stage indexed by n is annihilated by ℓ^n. -/
structure Tower (ℓ : ℕ) [Fact ℓ.Prime] where
  obj : ℕ → Ab.{1}
  step : ∀ n, obj (n + 1) ⟶ obj n
  killed : ∀ n (x : obj n), (ℓ ^ n : ℕ) • x = 0

namespace Tower

variable {ℓ : ℕ} [Fact ℓ.Prime] {A B C : Tower ℓ}

local instance residueModule (A : Tower ℓ) (n : ℕ) : Module (ZMod (ℓ ^ n)) (A.obj n) :=
  AddCommGroup.zmodModule (A.killed n)

local instance stageModule (A : Tower ℓ) (n : ℕ) : Module ℤ_[ℓ] (A.obj n) :=
  Module.compHom _ (PadicInt.toZModPow n : ℤ_[ℓ] →+* ZMod (ℓ ^ n))

/-- Every additive map from a higher to a lower stage commutes with reduced scalars. -/
theorem stage_smul {m n : ℕ} (h : m ≤ n)
    (f : A.obj n ⟶ B.obj m) (r : ℤ_[ℓ]) (x : A.obj n) :
    f (r • x) = r • f x := by
  change f (PadicInt.toZModPow n r • x) = PadicInt.toZModPow m r • f x
  rw [← PadicInt.cast_toZModPow m n h r, ZMod.cast_eq_val, Nat.cast_smul_eq_nsmul,
    ← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ n)), ZMod.natCast_zmod_val]

/-- The inverse limit as a submodule of the product. -/
def compatible (A : Tower ℓ) : Submodule ℤ_[ℓ] (∀ n, A.obj n) where
  carrier x := ∀ n, A.step n (x (n + 1)) = x n
  zero_mem' n := map_zero (A.step n).hom
  add_mem' {x y} hx hy n := by
    change A.step n (x (n + 1) + y (n + 1)) = x n + y n
    rw [map_add, hx n, hy n]
  smul_mem' r x hx n := by
    change A.step n (r • x (n + 1)) = r • x n
    rw [stage_smul (Nat.le_succ n), hx n]

/-- The ℓ-adic module of compatible families. -/
abbrev limit (A : Tower ℓ) : Type 1 := A.compatible

/-- Compatible additive maps act ℤ_[ℓ]-linearly on the inverse limits. -/
def map (f : ∀ n, A.obj n ⟶ B.obj n)
    (h : ∀ n, f (n + 1) ≫ B.step n = A.step n ≫ f n) :
    A.limit →ₗ[ℤ_[ℓ]] B.limit where
  toFun x := ⟨fun n ↦ f n (x.val n), fun n ↦ by
    change (f (n + 1) ≫ B.step n) (x.val (n + 1)) = f n (x.val n)
    rw [h n, AddCommGrpCat.comp_apply, x.property n]⟩
  map_add' x y := Subtype.ext (funext fun n ↦ map_add (f n).hom (x.val n) (y.val n))
  map_smul' r x := Subtype.ext (funext fun n ↦ stage_smul le_rfl (f n) r (x.val n))

theorem map_apply (f : ∀ n, A.obj n ⟶ B.obj n)
    (h : ∀ n, f (n + 1) ≫ B.step n = A.step n ≫ f n) (x : A.limit) (n : ℕ) :
    (map f h x).val n = f n (x.val n) := rfl

theorem map_id (A : Tower ℓ) :
    map (A := A) (B := A) (fun n ↦ 𝟙 (A.obj n)) (by simp) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  rfl

theorem map_comp (f : ∀ n, A.obj n ⟶ B.obj n)
    (hf : ∀ n, f (n + 1) ≫ B.step n = A.step n ≫ f n)
    (g : ∀ n, B.obj n ⟶ C.obj n)
    (hg : ∀ n, g (n + 1) ≫ C.step n = B.step n ≫ g n) :
    map (A := A) (B := C) (fun n ↦ f n ≫ g n) (by
      intro n
      rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc]) =
    (map g hg).comp (map f hf) := by
  apply LinearMap.ext
  intro x
  rfl

end Tower

end HodgeConjecture.EtaleAdic
