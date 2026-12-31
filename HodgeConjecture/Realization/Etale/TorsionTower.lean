module

public import HodgeConjecture.Realization.Etale.AdicLimit
public import Mathlib.RingTheory.Localization.BaseChange

/-!
# The Tate module of an abelian group

Use the existing ℓ-adic tower with stages G[ℓ^n] and transition
multiplication by ℓ. Every nonzero compatible sequence survives
rationalization, even if the original group is torsion.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleAdic

open CategoryTheory
open scoped TensorProduct

variable (ℓ : ℕ) [Fact ℓ.Prime] (G : Ab.{1})

def torsionAt (n : ℕ) : AddSubgroup G where
  carrier := {x | (ℓ ^ n : ℕ) • x = 0}
  zero_mem' := smul_zero _
  add_mem' {x y} hx hy := by
    change (ℓ ^ n : ℕ) • (x + y) = 0
    rw [smul_add, show (ℓ ^ n : ℕ) • x = 0 from hx, show (ℓ ^ n : ℕ) • y = 0 from hy,
      add_zero]
  neg_mem' {x} hx := by
    change (ℓ ^ n : ℕ) • (-x) = 0
    rw [smul_neg, show (ℓ ^ n : ℕ) • x = 0 from hx, neg_zero]

def torsionStep (n : ℕ) : torsionAt ℓ G (n + 1) →+ torsionAt ℓ G n where
  toFun x := ⟨ℓ • x.val, by
    change (ℓ ^ n : ℕ) • (ℓ • x.val) = 0
    rw [← mul_smul, ← pow_succ]
    exact x.property⟩
  map_zero' := Subtype.ext (show ℓ • (0 : G) = 0 from smul_zero ℓ)
  map_add' x y := Subtype.ext (smul_add ℓ x.val y.val)

def torsionTower : Tower ℓ where
  obj n := AddCommGrpCat.of (torsionAt ℓ G n)
  step n := AddCommGrpCat.ofHom (torsionStep ℓ G n)
  killed n x := by
    apply Subtype.ext
    exact (x.property : (ℓ ^ n : ℕ) • x.val = 0)

abbrev Tate := (torsionTower ℓ G).limit
abbrev rationalTate := ℚ_[ℓ] ⊗[ℤ_[ℓ]] Tate ℓ G

namespace Tate

variable {ℓ : ℕ} [Fact ℓ.Prime] {G H : Ab.{1}}

def entry (z : Tate ℓ G) (n : ℕ) : G := (z.val n).val

theorem entry_zero (z : Tate ℓ G) : entry z 0 = 0 := by
  have h : (ℓ ^ 0 : ℕ) • entry z 0 = 0 := (z.val 0).property
  rwa [pow_zero, one_smul] at h

theorem step (z : Tate ℓ G) (n : ℕ) : ℓ • entry z (n + 1) = entry z n :=
  congrArg Subtype.val (z.property n)

theorem shift (z : Tate ℓ G) (n k : ℕ) :
    (ℓ ^ k : ℕ) • entry z (n + k) = entry z n := by
  induction k with
  | zero => rw [pow_zero, one_smul, Nat.add_zero]
  | succ k ih => rw [pow_succ, mul_smul, ← Nat.add_assoc, step, ih]

@[ext]
theorem ext {z w : Tate ℓ G} (h : ∀ n, entry z n = entry w n) : z = w :=
  Subtype.ext (funext fun n ↦ Subtype.ext (h n))

/-- A compatible sequence starting at zero is automatically in the
ℓ-power torsion groups at the prescribed levels. -/
def ofSequence (z : ℕ → G) (h₀ : z 0 = 0) (h : ∀ n, ℓ • z (n + 1) = z n) :
    Tate ℓ G :=
  ⟨fun n ↦ ⟨z n, by
      change (ℓ ^ n : ℕ) • z n = 0
      induction n with
      | zero => rw [h₀, smul_zero]
      | succ n ih => rw [pow_succ, mul_smul, h, ih]⟩,
    fun n ↦ Subtype.ext (h n)⟩

def mapAt (f : G ⟶ H) (n : ℕ) : torsionAt ℓ G n →+ torsionAt ℓ H n where
  toFun x := ⟨f x.val, by
    change (ℓ ^ n : ℕ) • f x.val = 0
    rw [← map_nsmul, show (ℓ ^ n : ℕ) • x.val = 0 from x.property, map_zero]⟩
  map_zero' := Subtype.ext (map_zero f.hom)
  map_add' x y := Subtype.ext (map_add f.hom x.val y.val)

def map (f : G ⟶ H) : Tate ℓ G →ₗ[ℤ_[ℓ]] Tate ℓ H :=
  Tower.map (A := torsionTower ℓ G) (B := torsionTower ℓ H)
    (fun n ↦ AddCommGrpCat.ofHom (mapAt (ℓ := ℓ) f n)) (by
      intro n
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro x
      exact Subtype.ext (map_nsmul f.hom ℓ x.val).symm)

theorem map_entry (f : G ⟶ H) (z : Tate ℓ G) (n : ℕ) :
    entry (map f z) n = f (entry z n) := rfl

theorem one_tmul_eq_zero (z : Tate ℓ G) :
    (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] z = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, TensorProduct.tmul_zero]⟩
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ_[ℓ])
    (TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] (Tate ℓ G) 1) (m := z)).mp h
  have hn := mem_nonZeroDivisors_iff_ne_zero.mp s.property
  change s.val • z = 0 at hs
  rw [PadicInt.unitCoeff_spec hn, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at hs
  have hk : (ℓ ^ s.val.valuation : ℕ) • z = 0 :=
    (PadicInt.unitCoeff hn).isUnit.smul_eq_zero.mp hs
  apply ext
  intro n
  rw [← shift z n s.val.valuation]
  exact congrArg (fun w : Tate ℓ G ↦ entry w (n + s.val.valuation)) hk

end Tate

end HodgeConjecture.EtaleAdic
