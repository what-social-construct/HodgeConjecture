# The fixed diagonal and `aVanishingCycle`

Working note, 2026-12-30. Signed ruling at [5c473b1](https://github.com/what-social-construct/HodgeConjecture/commit/5c473b1b6a4709de7061578e3d9197e47fa416d3). Follow-up to
[the generic-fiber calculation](0087-generic-fiber.md) on
[e02b875](https://github.com/what-social-construct/HodgeConjecture/commit/e02b875dd4c008bfe174f9e830fcf15f29b1d255).
Lean names below omit the prefix `HodgeConjecture`.

Let $L=\mathbb P^1_{\mathbb C}$, $X=L\times_{\mathbb C}L$,
$p_1,p_2:X\to L$ be the projections, $\tau$ the exchange,
$d(t)=(t,t)$ and $s(t)=(0,t)$. For every prime $\ell$ and every
$a\in H^2_\ell(L,1)$ the signed ruling map is

$$
 A(a)=p_2^*a-p_1^*a=(\tau^*-1)p_1^*a.
$$

The checked identities **$d^*A=0$ and $s^*A=1$** separate two questions.
The class restricts to zero on the fixed locus. A second restriction
recovers the entire input, so a nonzero input always survives on $X$.

## Which cohomology groups

The implementation uses schemes in universe zero. Define

$$
 B_n^i(Y)=
 \operatorname{Ext}^i_{\operatorname{Ab}(\mathrm{Sch}_{\mathrm{ét}})}
   (\mathbf Z[h_Y],\mu_{\ell^n}),\qquad
 H^i_\ell(Y,1)=\mathbf Q_\ell\otimes_{\mathbf Z_\ell}
   \varprojlim_n B_n^i(Y).
$$

Here $h_Y$ is the representable presheaf on the big étale site,
and $\mathbf Z[h_Y]$ denotes its sheafified free abelian group.
The shift starting at $n=0$ includes a trivial stage.

* [BigCohomology](../../HodgeConjecture/Realization/Etale/BigCohomology.lean)
  lifts the representable one universe to form the Ext bifunctor, following
  the construction of Mathlib's `Sheaf.cohomologyPresheafFunctor`.
  [PointVanishing](../../HodgeConjecture/Realization/Etale/PointVanishing.lean)
  proves `EtaleCohomology.point_subsingleton` in every positive degree
  for every abelian sheaf at a separably closed field. A cover of such
  a point contains its identity in the covering sieve. This makes
  evaluation exact and the free sheaf projective.
* [TateTower](../../HodgeConjecture/Realization/Etale/TateTower.lean)
  sheafifies the roots of unity in the units of the global sections.
  The transition is the $\ell$th power. `EtaleTate.mu_killed` and
  `EtaleCohomology.killed` give the scalar annihilators.
* [AdicLimit](../../HodgeConjecture/Realization/Etale/AdicLimit.lean)
  constructs the $\mathbf Z_\ell$-module of compatible families.
  [TateCohomology](../../HodgeConjecture/Realization/Etale/TateCohomology.lean)
  defines `EtaleTate.rational` and `pull`. The finite maps commute
  with transition by naturality. Pullback respects composition before
  and after extension of scalars.

These are actual groups and pullbacks built on Mathlib's
`Scheme.etaleTopology`. The subsequent [comparison of sites](0089-etale-sites.md) proves
the small-site comparison and compatibility with the power maps.
Comparison with Mathlib's pro-étale `Scheme.EllAdicCohomology` remains open.

## What vanishes

[QuadricFixedDiagonal](../../HodgeConjecture/Geometry/QuadricFixedDiagonal.lean)
proves `fixed_iff_unique` on all test schemes and `fixed_isLimit`.
The actual scheme diagonal is the equalizer of exchange and identity.

[QuadricDiagonal](../../HodgeConjecture/Realization/Etale/QuadricDiagonal.lean)
and [QuadricReconstruction](../../HodgeConjecture/Realization/Etale/QuadricReconstruction.lean)
use the namespace `QuadricEtale`. Write $R=\operatorname{im}p_1^*+
\operatorname{im}p_2^*$. Without any rank calculation, the declarations
`difference_first`, `ruling_kernel`, `signed_le_image`,
`image_le_kernel` and `probe_signed` give

$$
 R\cap\ker d^*=\operatorname{im}A
 \subseteq \operatorname{im}(\tau^*-1)\subseteq\ker d^*,
 \qquad s^*A=1.
$$

Here $A$ is `aVanishingCycle`. The last identity uses point
vanishing to kill the constant first coordinate of $s$.
`image_eq_kernel_iff` identifies equality on the right with absence
of a nonzero invariant class restricting to zero. `kernel_eq_signed_iff`
identifies $\ker d^*=\operatorname{im} A$ with $R=H^2_\ell(X,1)$.

[QuadricProjector](../../HodgeConjecture/Realization/Etale/QuadricProjector.lean)
constructs the equivariant projector

$$
 P=A\,\frac{s^*-s^*\tau^*}{2}.
$$

`signedProjector_idempotent`, `signedProjector_commute`,
`signedProjector_range` and `restrict_signedProjector` give
$P^2=P$, $P\tau^*=\tau^*P$, $\operatorname{im}P=\operatorname{im}A$
and $d^*P=0$. Division takes place in $\mathbf Q_\ell$, including
for $\ell=2$. `signedProjector_eq_iff` determines when $P=(1-\tau^*)/2$.

## Comparison with the shrinking sphere

[QuadricDiagonalBetti](../../HodgeConjecture/Realization/Betti/QuadricDiagonal.lean)
identifies the earlier graph test with pullback by the same scheme
diagonal, followed by the line coordinate. Its `range_difference`,
`pullback_kernel_delta`, `pullback_kernel_specialize` and
`pullback_kernel_collision` prove

$$
 \operatorname{im}(\tau_B^*-1)=\ker d_B^*
 =\mathbf Q\delta=\ker(\mathrm{specialize})
 =\ker(\mathrm{comparison}_0),\qquad \delta=h_2-h_1\ne0 .
$$

The map `specialize` uses the existing ruling identification of
smooth Betti cohomology with homology, then pushes homology to the
cone. `comparison` at zero takes values in supported cohomology of
the square-map fiber. `rulings_difference_first` identifies the
image of $h_1$ with the shrinking sphere. No étale specialization
map to the singular fiber is asserted.

[QuadricBettiComparison](../../HodgeConjecture/Realization/Etale/QuadricBettiComparison.lean)
sends $h_j$ to $p_j^*a$. For $a\ne0$,
`QuadricBettiEtale.preimage_kernel` recovers the Betti specialization
kernel as the inverse image of the étale restriction kernel.
[QuadricScalarExtension](../../HodgeConjecture/Realization/Etale/QuadricScalarExtension.lean)
proves `extended_injective` for any such $a$ after extending Betti
scalars to $\mathbf Q_\ell$. `extended_delta` and `extended_swap`
identify the signed classes and intertwine exchange. This is an
explicit comparison on the ruling basis. Its equality with the
canonical Artin comparison would require compatibility with cycle classes.

In the product Chow group, the class $[\Gamma_\tau]-[\Delta_X]$
is invisible to both projection degrees by note 0087. Its geometric
graph difference on Betti cohomology has the nonzero image above.
Neither the full degree kernel in Chow nor a general Hodge obstruction
space is identified with that line.

## The two original geometric inputs

[Note 0090](0090-kummer-line.md) now constructs a particular nonzero input
and derives both computations below from the single surface bound modulo $\ell$.

For a fixed prime, `QuadricEtale.vanishing_line` in
[QuadricVanishingLine](../../HodgeConjecture/Realization/Etale/QuadricVanishingLine.lean)
takes exactly these inputs.

1. `LineCoordinates ℓ` gives additive isomorphisms
   $B_n^2(L)\simeq\mathbf Z/\ell^n$ compatible with reduction at
   every stage. [AdicGenerator](../../HodgeConjecture/Realization/Etale/AdicGenerator.lean)
   constructs the integral and rational linear equivalences on the limit.
   The class $u$ mapping to one is nonzero. Identifying $u$ with
   $c_1(\mathcal O(1))$ requires a normalization.
2. `QuadricBound ℓ` gives finiteness and
   $|B_n^2(X)|\le(\ell^n)^2$ at every stage. In
   [QuadricTorsion](../../HodgeConjecture/Realization/Etale/QuadricTorsion.lean),
   the two sections split the sum of the two projection pullbacks on
   finite levels. The bound then proves surjectivity by counting.
   `reconstruct` recovers $z=p_1^*d^*z+A(s^*z)$ from generation alone.
   The formula is compatible across the tower, so it passes to the
   limit without requiring an exactness theorem for inverse limits.

With both inputs the result is

$$
 \operatorname{im}(\tau^*-1)=\ker d^*=\mathbf Q_\ell A(u),
 \qquad A(u)\ne0 .
$$

`QuadricBettiEtale.rulingEquiv` then identifies
$\mathbf Q_\ell\otimes_{\mathbf Q}H^2_B(X,\mathbf Q)$ with
$H^2_\ell(X,1)$ using the chosen normalization.
A smaller independent target for the kernel equality alone is
`QuadricTorsion.Generated ℓ n` for every $n$. Alternatively
`QuadricEtale.SizeBound` uses the actual line group orders and
requires no coordinates.

## Axiom source audit

Hodge pins Lean 4.35.0 and Mathlib `56a00585`. The source snapshots
below were inspected independently. No Axiom dependency was added.

* [Axiom Stacks](https://github.com/AxiomMath/Stacks/tree/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e)
  at `d759079` uses Lean 4.37.0 and Mathlib `b19a33db`.
  [Cohomology over an object](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/CategoryTheory/Sites/GlobalSections/CohomologyOverAnObject.lean#L343)
  (`h'AddEquivHOver`) and [big-to-small comparison](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/AlgebraicGeometry/EtaleCohomology/ComparingBigSmall/SheafCohomology.lean#L154)
  (`bigSmallEtaleSheafCohomologyIso`) indicate the first transport step.
  Match the universe-lifted free representable to slice cohomology,
  then compare with the bounded sites and transport the power transitions.
  See also [Stacks 03YX](https://stacks.math.columbia.edu/tag/03YX).
* [The smooth proper curve calculation](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/AlgebraicGeometry/EtaleCohomology/Curves/SecondCohomologyOfRootsOfUnity.lean#L252)
  (`sheafHTwoRootsOfUnityAddEquivZMod`) computes a cyclic group
  for each invertible $n$ over an algebraically closed field.
  Its Kummer formula offers a degree normalization
  ([Stacks 03RQ](https://stacks.math.columbia.edu/tag/03RQ)).
  To supply `LineCoordinates` for the glued projective line, one
  also needs compatibility of these coordinates under the power maps.
* [Proper Künneth](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/AlgebraicGeometry/EtaleCohomology/ProperKunneth/KunnethFiniteType.lean#L68)
  (`isIso_etaleKunnethCompositeMap_zmod_of_finiteType`) is a derived
  statement for $\mathbf Z/n$-modules over a separably closed field.
  The remaining step is to extract the degree-two bound for the two
  projective lines with the indicated coefficients. The
  [small-site inverse-limit construction](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/AlgebraicGeometry/EtaleCohomology/LAdicSheaves/Cohomology.lean)
  uses a tower starting at exponent one.
* [Axiom Weil's projective Artin comparison](https://github.com/AxiomMath/Weil/blob/27cdb2049be62ee2911429b47f54774078450e32/Weil/AlgebraicGeometry/ComplexPoints/Betti/ArtinComparison.lean#L187)
  and [its rational-limit equivalence](https://github.com/AxiomMath/Weil/blob/27cdb2049be62ee2911429b47f54774078450e32/Weil/AlgebraicGeometry/ComplexPoints/Betti/LAdicRank.lean#L478)
  at `27cdb20` use small-site constant coefficients and analytic sheaf
  cohomology. Applying them here would also require changing the
  coefficient model and relating the analytic endpoint to the project's
  singular cochains. The present argument avoids these imports.

## Verification

Run `LEAN_NUM_THREADS=1 make LAKE='lake --no-cache' check-quadric-specialization`
from the repository root. Lean 4.35.0 passed the 278 import checks, the
5,010-job build and 34 examples. The [declaration audit](../QuadricSpecializationVerification.lean)
checked 788 named declarations, including 155 new ones from the
15 modules above, for the allowed axioms `propext`, `Classical.choice`
and `Quot.sound`. It also runs the existing geometric dependency checks.
