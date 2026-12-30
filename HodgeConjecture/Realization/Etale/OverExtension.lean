module

public import HodgeConjecture.Realization.Etale.SmallSite
public import HodgeConjecture.Realization.Etale.OverSum
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Exact extension of abelian sheaves from the small étale site

Pass through the big site over X. Extension out of the slice is the
sheafification of the direct sum indexed by structure maps to X.
It preserves monomorphisms by exactness of direct sums and sheafification.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.EtaleCohomology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

variable (X : Scheme.{0})

/-- Extension from the slice site to the absolute site. -/
def extendOver : overSheaf X ⥤ SiteSheaf :=
  sheafToPresheaf _ _ ⋙ overSum X ⋙ presheafToSheaf _ _

def extendOverAdj : extendOver X ⊣ restrictOver X :=
  ((overSumAdj X).comp (sheafificationAdjunction Scheme.etaleTopology Ab.{1})).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf _ _) (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)

instance extendOver_preservesFiniteColimits : PreservesFiniteColimits (extendOver X) := by
  have := (extendOverAdj X).isLeftAdjoint
  infer_instance

instance extendOver_preservesMonomorphisms : (extendOver X).PreservesMonomorphisms := by
  have : (sheafToPresheaf (Scheme.etaleTopology.over X) Ab.{1}).PreservesMonomorphisms := inferInstance
  have : (presheafToSheaf Scheme.etaleTopology.{0} Ab.{1}).PreservesMonomorphisms := inferInstance
  unfold extendOver
  infer_instance

instance extendOver_preservesFiniteLimits : PreservesFiniteLimits (extendOver X) := by
  have : PreservesBinaryBiproducts (extendOver X) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : (extendOver X).Additive := Functor.additive_of_preservesBinaryBiproducts _
  have : (extendOver X).PreservesHomology :=
    (extendOver X).preservesHomology_of_preservesMonos_and_cokernels
  exact (extendOver X).preservesFiniteLimits_of_preservesHomology

/-- The exact left adjoint to restriction from all schemes to étale X-schemes. -/
def extendToBig : smallSheaf X ⥤ SiteSheaf := extendSmall X ⋙ extendOver X

def bigSmallAdj : extendToBig X ⊣ restrictSmall X :=
  (extendSmallAdj X).comp (extendOverAdj X)

instance extendToBig_preservesFiniteLimits : PreservesFiniteLimits (extendToBig X) :=
  comp_preservesFiniteLimits _ _

instance extendToBig_preservesFiniteColimits : PreservesFiniteColimits (extendToBig X) :=
  comp_preservesFiniteColimits _ _

instance extendToBig_additive : (extendToBig X).Additive := by
  have : PreservesBinaryBiproducts (extendToBig X) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

instance restrictSmall_additive : (restrictSmall X).Additive := by
  have : PreservesBinaryBiproducts (restrictSmall X) :=
    preservesBinaryBiproducts_of_preservesBinaryProducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

end HodgeConjecture.EtaleCohomology
