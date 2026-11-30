import HodgeDiagonal.AffineEvaluation
import HodgeDiagonal.RelativeEvaluation
import HodgeDiagonal.NormalizedSymbol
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
#check HodgeConjecture.HodgeDiagonal.ordinaryTest
#check HodgeConjecture.HodgeDiagonal.evaluateElement
#check HodgeConjecture.HodgeDiagonal.evaluate
#check HodgeConjecture.HodgeDiagonal.evaluateRelative
#check HodgeConjecture.HodgeDiagonal.affineTestPoint_bijective
#check HodgeConjecture.HodgeDiagonal.affineHodgeZeroEquiv
#check HodgeConjecture.HodgeDiagonal.evaluate_affine
#check HodgeConjecture.HodgeDiagonal.affineHodgeZeroEquiv_natural
#check HodgeConjecture.HodgeDiagonal.representedHodgeZeroEquiv
#check HodgeConjecture.HodgeDiagonal.relativeHodgeZeroEquivKer
#check HodgeConjecture.HodgeDiagonal.relativeHodgeZeroEquivKer_val
#check HodgeConjecture.HodgeDiagonal.representedRelativeHodgeZeroEquivKer
#check HodgeConjecture.HodgeDiagonal.representedRelativeHodgeZeroEquivKer_val
#check HodgeConjecture.HodgeDiagonal.evaluateRelative_symbolClass_zero
#check HodgeConjecture.HodgeDiagonal.evaluateRelative_eq_one_of_localSymbol
#check HodgeConjecture.HodgeDiagonal.evaluateRelative_diagonal_eq_one

noncomputable section

open CategoryTheory New.Variety
open HodgeConjecture.HodgeDiagonal

namespace HodgeHandoffVerification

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

end HodgeHandoffVerification

#print axioms HodgeConjecture.HodgeDiagonal.affineTestPoint_bijective
#print axioms HodgeConjecture.HodgeDiagonal.affineHodgeZeroEquiv
#print axioms HodgeConjecture.HodgeDiagonal.evaluate_affine
#print axioms HodgeConjecture.HodgeDiagonal.affineHodgeZeroEquiv_natural
#print axioms HodgeConjecture.HodgeDiagonal.relativeHodgeZeroEquivKer
#print axioms HodgeConjecture.HodgeDiagonal.relativeHodgeZeroEquivKer_val
#print axioms HodgeConjecture.HodgeDiagonal.representedRelativeHodgeZeroEquivKer
#print axioms HodgeConjecture.HodgeDiagonal.representedRelativeHodgeZeroEquivKer_val
#print axioms HodgeConjecture.HodgeDiagonal.evaluateRelative_symbolClass_zero
#print axioms HodgeConjecture.HodgeDiagonal.evaluateRelative_diagonal_eq_one
#print axioms HodgeHandoffVerification.surjective_represented_complement_forget

open Lean Elab Command in
run_cmd do
  let declarations := [
    `HodgeConjecture.HodgeDiagonal.affineTestPoint_bijective,
    `HodgeConjecture.HodgeDiagonal.affineHodgeZeroEquiv,
    `HodgeConjecture.HodgeDiagonal.evaluate_affine,
    `HodgeConjecture.HodgeDiagonal.affineHodgeZeroEquiv_natural,
    `HodgeConjecture.HodgeDiagonal.relativeHodgeZeroEquivKer,
    `HodgeConjecture.HodgeDiagonal.relativeHodgeZeroEquivKer_val,
    `HodgeConjecture.HodgeDiagonal.representedRelativeHodgeZeroEquivKer,
    `HodgeConjecture.HodgeDiagonal.representedRelativeHodgeZeroEquivKer_val,
    `HodgeConjecture.HodgeDiagonal.evaluateRelative_symbolClass_zero,
    `HodgeConjecture.HodgeDiagonal.evaluateRelative_diagonal_eq_one,
    `HodgeHandoffVerification.surjective_represented_complement_forget]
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
