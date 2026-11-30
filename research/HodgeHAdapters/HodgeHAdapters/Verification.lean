import HodgeHAdapters.AffineEvaluation
import HodgeHAdapters.RelativeEvaluation
import HodgeHAdapters.NormalizedSymbol
import Lean

/-!
Focused verification of the generic degree-zero handoff against the actual
`New.Variety.HodgeH` functor. No field-pair or collision specialization is
imported. The final example obtains formal unramifiedness of the represented
complement from a surjective coordinate map; it does not assume that every
surjective map describes a clopen complement.

The upstream diagonal existence theorem retains its own atlas hypotheses.
The normalization exports below compute the empty symbol and the value of a
supplied local diagonal symbol; they do not manufacture atlas data.
-/

#check New.Variety.HodgeH
#check New.Variety.HodgeH.map
#check New.Variety.exists_diagonal_class
#check HodgeConjecture.HodgeAdapters.ordinaryTest
#check HodgeConjecture.HodgeAdapters.evaluateElement
#check HodgeConjecture.HodgeAdapters.evaluate
#check HodgeConjecture.HodgeAdapters.evaluateRelative
#check HodgeConjecture.HodgeAdapters.affineTestPoint_bijective
#check HodgeConjecture.HodgeAdapters.affineHodgeZeroEquiv
#check HodgeConjecture.HodgeAdapters.evaluate_affine
#check HodgeConjecture.HodgeAdapters.affineHodgeZeroEquiv_natural
#check HodgeConjecture.HodgeAdapters.representedHodgeZeroEquiv
#check HodgeConjecture.HodgeAdapters.relativeHodgeZeroEquivKer
#check HodgeConjecture.HodgeAdapters.relativeHodgeZeroEquivKer_val
#check HodgeConjecture.HodgeAdapters.representedRelativeHodgeZeroEquivKer
#check HodgeConjecture.HodgeAdapters.representedRelativeHodgeZeroEquivKer_val
#check HodgeConjecture.HodgeAdapters.evaluateRelative_symbolClass_zero
#check HodgeConjecture.HodgeAdapters.evaluateRelative_eq_one_of_localSymbol
#check HodgeConjecture.HodgeAdapters.evaluateRelative_diagonal_eq_one

noncomputable section

open CategoryTheory New.Variety
open HodgeConjecture.HodgeAdapters

namespace HodgeHAdapters.Verification

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- With the actual representation square supplied, a surjective coordinate
map needs no separately assumed unramifiedness of its target. The resulting
additive square identifies actual support forgetting with kernel inclusion. -/
theorem surjective_represented_complement_forget
    {k : Type} [Field k] (A D : CommAlg k)
    [Algebra.FormallyUnramified k A]
    (q : A ⟶ D) (hq : Function.Surjective q)
    {X : CommAlg k ⥤ Type 1} (U : Subfunctor X)
    (eX : reprBy A ≅ X) (eU : reprBy D ≅ U.toFunctor)
    (hrep : eU.hom ≫ U.ι = reprMap q ≫ eX.hom) :
    ∃ e : HodgeH (relFreeAb U) 0 ≃+ q.hom.toAddMonoidHom.ker,
      (q.hom.toAddMonoidHom.ker.subtype).comp e.toAddMonoidHom =
        (representedHodgeZeroEquiv A eX).toAddMonoidHom.comp
          (HodgeH.map (q := 0) (relFreeAb.π U)).toAddMonoidHom := by
  letI : Algebra.FormallyUnramified k D :=
    Algebra.FormallyUnramified.of_surjective q.hom hq
  refine ⟨representedRelativeHodgeZeroEquivKer A D U q eX eU hrep, ?_⟩
  apply AddMonoidHom.ext
  intro δ
  exact representedRelativeHodgeZeroEquivKer_val A D U q eX eU hrep δ

end HodgeHAdapters.Verification

#print axioms HodgeConjecture.HodgeAdapters.affineTestPoint_bijective
#print axioms HodgeConjecture.HodgeAdapters.affineHodgeZeroEquiv
#print axioms HodgeConjecture.HodgeAdapters.evaluate_affine
#print axioms HodgeConjecture.HodgeAdapters.affineHodgeZeroEquiv_natural
#print axioms HodgeConjecture.HodgeAdapters.relativeHodgeZeroEquivKer
#print axioms HodgeConjecture.HodgeAdapters.relativeHodgeZeroEquivKer_val
#print axioms HodgeConjecture.HodgeAdapters.representedRelativeHodgeZeroEquivKer
#print axioms HodgeConjecture.HodgeAdapters.representedRelativeHodgeZeroEquivKer_val
#print axioms HodgeConjecture.HodgeAdapters.evaluateRelative_symbolClass_zero
#print axioms HodgeConjecture.HodgeAdapters.evaluateRelative_diagonal_eq_one
#print axioms HodgeHAdapters.Verification.surjective_represented_complement_forget

open Lean Elab Command in
run_cmd do
  let declarations := [
    `HodgeConjecture.HodgeAdapters.affineTestPoint_bijective,
    `HodgeConjecture.HodgeAdapters.affineHodgeZeroEquiv,
    `HodgeConjecture.HodgeAdapters.evaluate_affine,
    `HodgeConjecture.HodgeAdapters.affineHodgeZeroEquiv_natural,
    `HodgeConjecture.HodgeAdapters.relativeHodgeZeroEquivKer,
    `HodgeConjecture.HodgeAdapters.relativeHodgeZeroEquivKer_val,
    `HodgeConjecture.HodgeAdapters.representedRelativeHodgeZeroEquivKer,
    `HodgeConjecture.HodgeAdapters.representedRelativeHodgeZeroEquivKer_val,
    `HodgeConjecture.HodgeAdapters.evaluateRelative_symbolClass_zero,
    `HodgeConjecture.HodgeAdapters.evaluateRelative_diagonal_eq_one,
    `HodgeHAdapters.Verification.surjective_represented_complement_forget]
  unless declarations.length = 11 ∧ declarations.eraseDups.length = 11 do
    throwError "Expected eleven distinct generic handoff declarations"
  let permitted : List Name := [`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  for declaration in declarations do
    unless env.contains declaration do
      throwError "Missing handoff declaration {declaration}"
    let axioms ← Lean.collectAxioms declaration
    for name in axioms do
      unless permitted.contains name do
        throwError "Unexpected axiom {name} in {declaration}"
    logInfo m!"PASS generic Hodge handoff axiom boundary: {declaration}; {axioms.toList}"

end
