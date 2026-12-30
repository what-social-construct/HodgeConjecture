# Big-to-small comparison for the signed ruling

Working note, 2026-12-30. The [signed ruling calculation](0088-etale-diagonal.md)
is at [5c473b1](https://github.com/what-social-construct/HodgeConjecture/commit/5c473b1b6a4709de7061578e3d9197e47fa416d3).
The comparison below is at [e4cd71b](https://github.com/what-social-construct/HodgeConjecture/commit/e4cd71b48f9c28581632c06c52fc081306877371).
All project names omit `HodgeConjecture.`.

## The theorem

For every `X : Scheme.{0}`, `F : Sheaf Scheme.etaleTopology Ab.{1}`
and `i : ℕ`, [`EtaleCohomology.bigSmall`](../../HodgeConjecture/Realization/Etale/BigSmall.lean)
is an additive equivalence

$$
 \operatorname{Ext}^i_{\operatorname{Ab}(\mathrm{Sch}_{\mathrm{ét}})}
   (\mathbf Z[h_X],F)
 \simeq H^i(X_{\mathrm{ét}},R_X F)
$$

where $R_X$ restricts to the étale schemes over $X$. The left side
is `EtaleCohomology.H F i X` from note 0088. The right side is
Mathlib's `Sheaf.H` on `X.smallEtaleTopology`, with the specified
universe of coefficients. For every $g:F\to G$,
`bigSmall_natural` says the equivalence carries the left coefficient map
to `Sheaf.H.map ((restrictSmall X).map g) i`. No condition on $X$
such as smoothness, properness or nonemptiness is needed.

### Exactness and the representing object

1. [SmallSite](../../HodgeConjecture/Realization/Etale/SmallSite.lean)
   defines `restrictSmall` as `restrictOver ⋙ overToSmall`, through
   the big site over $X$. Both functors are exact. For the second
   restriction, `extendSmallAdj` supplies the adjunction.
   `extendSmall_preservesFiniteLimits` uses the pointwise filtered
   colimit formula for the left Kan extension, with objects of the
   site in `Type 1` and morphisms in `Type`.
2. [OverSum](../../HodgeConjecture/Realization/Etale/OverSum.lean)
   constructs the left adjoint on abelian presheaves for the first
   restriction. On $T$ the value is
   $\bigoplus_{f:T\to X} G(T\xrightarrow{f}X)$.
   `overSumAdj` proves the adjunction and
   `overSum_preservesMonomorphisms` uses exactness of direct sums.
   [OverExtension](../../HodgeConjecture/Realization/Etale/OverExtension.lean)
   sheafifies, proves exactness and composes the two adjunctions to
   obtain `bigSmallAdj`.
3. `extendedSections` computes maps from the extension of the constant
   small sheaf $\mathbf Z$ by evaluation at the identity of $X$.
   `extendedZIso` uses the existing `freeSections` and full faithfulness
   of the covariant Yoneda embedding. Mathlib's `Adjunction.extEquiv`
   and `extEquiv_naturality_right₀` then compare all degrees.

The slice step is the comparison in
[Stacks, Tag 03YX](https://stacks.math.columbia.edu/tag/03YX).
The direct sum also handles the passage from the absolute site to the
slice. The proof uses the Hodge pin, Lean 4.35.0, with no new dependency.

## The Tate tower

For $\ell$ prime, $n\ge0$, write
$B^i_n(X)=H^i(X_{\mathrm{ét}},\mu_{\ell^n})$.
The small coefficient is the sheafification of roots of unity in global
units on étale $X$-schemes. The transition is $z\mapsto z^\ell$.

* [SmallRoots](../../HodgeConjecture/Realization/Etale/SmallRoots.lean)
  proves `EtaleTate.restrictMuIso` by commuting restriction with
  sheafification. `restrictMuIso_natural` compares the power maps.
* [TowerComparison](../../HodgeConjecture/Realization/Etale/TowerComparison.lean)
  gives `EtaleTate.stageEquiv`, `stageEquiv_step`, `integralEquiv`,
  `integralEquiv_apply` and `rationalEquiv`. The equivalences are
  additive at finite levels, $\mathbf Z_\ell$-linear on compatible
  families and $\mathbf Q_\ell$-linear after extending scalars.
  `EtaleAdic.Tower.limitEquiv` constructs the inverse coordinatewise.

These are objectwise comparisons natural in coefficients. Pullbacks
in the quadric argument still use the big site. No comparison with
a separately defined small-site inverse image along arbitrary scheme
maps, pro-étale cohomology or a specialization to the singular cone
is used here.

## What remains

[QuadricSmallSite](../../HodgeConjecture/Realization/Etale/QuadricSmallSite.lean)
proves `QuadricEtale.vanishing_line_of_small`. For
$L=\mathbf P^1_{\mathbf C}$ and $X=L\times_{\mathbf C}L$ its inputs are

1. `SmallLineCoordinates ℓ`, additive isomorphisms
   $B_n^2(L)\simeq\mathbf Z/\ell^n$ compatible with reduction.
2. `SmallQuadricBound ℓ`, finiteness of each $B_n^2(X)$ and order at
   most $\ell^{2n}$.

`lineCoordinatesOfSmall` and `quadricBound_of_small` supply the inputs
of `QuadricEtale.vanishing_line`. For the chosen coordinate-one class
$u$, exchange $\tau$ and the diagonal $d$ the conclusion is

$$
 \operatorname{im}(\tau^*-1)=\ker d^*=\mathbf Q_\ell A(u),
 \qquad A(u)\ne0,\quad A=\texttt{aVanishingCycle}.
$$

The two inputs are still open in Lean. The classical calculation after
Corollary 5.13 uses compatible complex roots, the finite-coefficient
comparison in [Milne, Theorem 1.4 and Section 21](https://www.jmilne.org/math/CourseNotes/LEC.pdf)
and the cells of the sphere and its square. The alternative sources in
[the Axiom audit](0088-etale-diagonal.md#axiom-source-audit) use a different
Lean pin and bounded sites. The new comparison reaches Mathlib's full
small site. Reusing those sources still requires identifying their site
and coefficients with this one. A useful first target is the line
coordinate at each level normalized by a common Kummer class, with
the transition square. The normalization fixes the scale of the
comparison on the two rulings.

## Verification

From the repository root run
`LEAN_NUM_THREADS=1 make LAKE='lake --no-cache' check-quadric-specialization`.
The 285 import checks, 5,028-job build, 38 examples and eight dependency
checks passed. The [quadric audit](../QuadricSpecializationVerification.lean)
checked 854 names, including 66 added here, against `propext`,
`Classical.choice` and `Quot.sound`.
