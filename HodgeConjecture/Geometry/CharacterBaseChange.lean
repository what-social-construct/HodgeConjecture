module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import Mathlib.Algebra.Category.Ring.Constructions

/-!
# Base change for character monoids

Character algebras commute with change of coefficients. On spectra,
base changing a split torus along its own structure map gives the
scheme product on which multiplication is defined.
-/

@[expose] public section

set_option autoImplicit false

namespace HodgeConjecture.MonomialAction

open AlgebraicGeometry CategoryTheory

universe u

variable (L : Type u) [AddCommMonoid L] {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S)

open scoped AlgebraMonoidAlgebra in
/-- The coefficient square of the character algebra is a pushout. -/
theorem characterPushout :
    IsPushout (CommRingCat.ofHom (algebraMap R (AddMonoidAlgebra R L))) (CommRingCat.ofHom f)
      (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom L f))
      (CommRingCat.ofHom (algebraMap S (AddMonoidAlgebra S L))) := by
  let : Algebra R S := f.toAlgebra
  exact CommRingCat.isPushout_of_isPushout R (AddMonoidAlgebra R L) S (AddMonoidAlgebra S L)

/-- Base change of affine monoid schemes along any ring homomorphism. -/
theorem characterPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom L f)))
      (Spec.map (CommRingCat.ofHom (algebraMap S (AddMonoidAlgebra S L))))
      (Spec.map (CommRingCat.ofHom (algebraMap R (AddMonoidAlgebra R L))))
      (Spec.map (CommRingCat.ofHom f)) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (characterPushout L f)

end HodgeConjecture.MonomialAction

end
