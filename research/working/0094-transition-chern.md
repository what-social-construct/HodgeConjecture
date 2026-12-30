# A common transition for the two Chern images

Working note, 2026-12-30. This follows [the sign comparison](0093-kummer-sign.md)
and the [chart calculation](0092-kummer-charts.md). The preceding Lean
and manuscript checkpoints are
`67c691404c04182f41d48ae9e02b2ef0d1e460da` and
`23ad451ee69a9aa6d08514003c397fe2dd3eb3ba`.

The Lean comparison and its focused audit are at
`a97dfa1048da1275a05a3bec2587ad342072e7aa`.

## What is compared

Take $L=\mathbf P^1_{\mathbf C}$ with charts at zero and infinity in that
order. Let $t$ be the Laurent coordinate on the overlap, and let
$\mathcal P$ be the existing `ProjectiveLineDeRham.TransitionPicard ℂ`.
Its elements are units on the overlap modulo changes of trivializations.
For every prime $\ell$ there are additive equivalences

$$
\mathbf Z \xrightarrow{\ \sim\ } \mathcal P
  \xrightarrow{\ \sim\ } H^1(L_{\mathrm{ét}},\mathbf G_m),
\qquad j\longmapsto[t^j]\longmapsto jh .
$$

Here $h$ is the ordered étale boundary of $t$. Define

$$
c_{\rm dR}:\mathcal P\longrightarrow H^2_{\rm dR}(L/\mathbf C),\qquad
c_\ell:\mathcal P\longrightarrow
 \varprojlim_n H^2(L_{\mathrm{ét}},\mu_{\ell^n}).
$$

The first map is the existing logarithmic Čech construction followed
by the scheme comparison. The second takes the Kummer boundaries of
the clutched class. Both maps are injective. Writing $\eta_n=\partial_{\ell^n} h$,
the isomorphism `chernEquiv` is defined on their additive images by

$$
\operatorname{im}c_{\rm dR}\xrightarrow{\ \sim\ }\operatorname{im}c_\ell,
\qquad c_{\rm dR}(x)\longmapsto c_\ell(x).
$$

In particular the scheme overlap class of $dt/t$ maps to $(\eta_n)_n$.
For every $x=[t^j]$ the scheme residue is the integer $j$ viewed in
$\mathbf C$. The $n$th étale component is $(j\bmod\ell^n)\eta_n$,
zero exactly when $\ell^n\mid j$. The calculation includes negative
exponents, $\ell=2$ and the trivial level $n=0$.

## Exact descent and orientation

All new names below are in `HodgeConjecture.ProjectiveLineTransition`
unless indicated otherwise.

1. [LineBoundaryExact](../../HodgeConjecture/Realization/Etale/LineBoundaryExact.lean)
   proves `EtaleLine.boundary_difference` for any abelian sheaf on the big
   étale site. The converse is `EtaleLine.boundary_zero`. Vanishing of
   $H^1(\mathbf A^1_{\mathbf C},\mathbf G_m)$ on the two charts gives
   `EtaleLine.units_boundary_surjective`.
2. [ProjectiveLineTransition](../../HodgeConjecture/Realization/ProjectiveLineTransition.lean)
   identifies the two chart restrictions with the polynomial maps to
   Laurent polynomials, sending the variables to $t$ and $t^{-1}$
   respectively. `chartCoboundary_eq` identifies infinity minus zero
   with the negative of the étale chart difference. Negation preserves
   the image subgroup. Thus `ker_clutchUnit` and `clutchUnit_surjective`
   give `clutchEquiv` and its small-site form `smallClutchEquiv`.
   The formula `clutchEquiv_transitionClass` keeps the representative
   unchanged.
3. [ProjectiveLineTransitionDegree](../../HodgeConjecture/Realization/ProjectiveLineTransitionDegree.lean)
   uses `EtaleRuling.laurent_unit` to express any unit as $b t^j$.
   A constant comes from a chart. The residue of the logarithmic
   differential recovers $j$, proving uniqueness. This yields `powers`,
   `residue_powers` and `deRham_injective`.
4. [ProjectiveLineTransitionComparison](../../HodgeConjecture/Realization/ProjectiveLineTransitionComparison.lean)
   uses `schemeComparisonIso`, `schemeOverlapClass_dlogT` and the
   [Kummer sign](0093-kummer-sign.md) to prove `chernEquiv_dlogT`.
   The integral injectivity uses `EtaleLine.hyperplane_order` and
   `EtaleAdic.Tower.smul_eq_zero_of_order`. No bound on either ambient
   cohomology group enters the comparison.

## Ordinary Chow classes and the signed cycle

For $z\in\mathrm{CH}_0(L)$ the map `chowTransition` sends $z$ to
$[t^{\deg z}]$. It uses the existing degree on the quotient, which
annihilates principal relations. It is surjective since $[\infty]$ has
degree one. The scheme de Rham composite agrees with the original
`ProjectiveLineSchemeCycleClass.integralCycleClass` for every $z$.
By `chernEquiv_chow` the corresponding étale image is
$(\deg z)(\eta_n)_n$. The normalization is by degree.

On $L\times L$, `infinity_signed` pulls back the étale image of
$[\infty]$ along the second projection and subtracts the first pullback.
The result is `EtaleRuling.integralCycle`. Its rational extension was
identified with `QuadricEtale.normalizedCycle` in note 0092.

**Scope.** The equivalence compares integral Chern images. It supplies
neither a comparison of the ambient cohomology theories nor a construction
of a general étale cycle map. Identifying an independently defined
twisting sheaf with the chosen transition requires its chart
trivializations. The full rational diagonal kernel still requires
`EtaleRuling.RationalCorner ℓ` or an equivalent input.

## Verification

Run `LEAN_NUM_THREADS=1 make LAKE='lake --no-cache' check-projective-line-transition`
from the repository root. The [audit](../ProjectiveLineTransitionVerification.lean)
lists every public declaration of the four modules and checks their axioms.
It traces the quotient, the Kummer sign, the two Chern images, the Chow
comparison and the signed ruling to their inputs.

On 2026-12-30 the focused Lean 4.35.0 target passed 336 layer checks,
a 4,568-job build, 11 examples, 40 named declaration checks and five
proof-dependency checks. The permitted axioms were `propext`,
`Classical.choice` and `Quot.sound`. The dependency checks exclude
`EtaleLine.LineBound`, `QuadricEtale.QuadricBound`,
`EtaleRuling.kummerChart` and `EtaleRuling.lineKernel_card` from the
five endpoints. The [manuscript](../../paper/main.pdf) built with
`latexmk -pdf main.tex`. The calculation appears in §5.5 on page 69
and the declaration table on page 120 of this build.
