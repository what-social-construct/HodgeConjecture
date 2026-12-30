# Kummer coordinates on the chart kernels

Working note, 2026-12-30. The [Kummer calculation](0090-kummer-line.md)
and [collision criterion](0091-quadric-collision.md) are at
`34c2f3a222f8f61f73dfd07b79987cf70afd5c5f`. The previous manuscript
checkpoint is `ad33d4d1fd5a5a45d508c105146bf7c3ed6f1d20`.

The seven Lean modules and joint audit are at
`67c691404c04182f41d48ae9e02b2ef0d1e460da`.

## What the two constructions have in common

Fix a prime $\ell$ and $n\in\mathbf N$, with no exclusion at $2$.
Let $L=\mathbf P^1_{\mathbf C}$, $X=L\times_{\mathbf C}L$,
$d:L\to X$ the diagonal and $p_i$ the projections. Let
$j_{ab}:\mathbf A^2\to X$ be the four product charts, with $j=j_{00}$.
Set

$$
 B_n(Y)=H^2(Y_{\mathrm{ét}},\mu_{\ell^n}),\qquad
 J_n=\bigcap_{a,b}\ker(j_{ab}^*:B_n(X)\to B_n(\mathbf A^2)).
$$

Use the Laurent transition of note 0090, with Kummer class $\eta_n$ on
$L$. Write $v_n=p_2^*\eta_n-p_1^*\eta_n$. The two pullbacks give a
bijection **onto the joint chart kernel** at every level,

$$
  (\mathbf Z/\ell^n)^2 \longrightarrow J_n,\qquad
  (a,b)\longmapsto p_1^*(a\eta_n)+p_2^*(b\eta_n).
$$

In particular $J_n\cap\ker d^*$ consists of the unique multiples $k v_n$
for $k\in\mathbf Z/\ell^n$. At $n=0$ the coefficient group is trivial.
At $n=1$ this is exactly the signed chart subgroup of note 0091.
This proves equality of subgroups. A comparison between two *chosen*
generators would additionally have to track the conventions for composing
the two connecting morphisms.

## Finite-level proof and declarations

Lean names below omit `HodgeConjecture.` and, where unqualified,
`EtaleRuling.`. The site comparison is `EtaleTate.stageEquiv`.
Pullbacks are taken on the big site as in note 0089.

1. [KummerRestriction](../../HodgeConjecture/Realization/Etale/KummerRestriction.lean)
   identifies the transported obstruction $b_n$ with the map induced by
   $\mu_{\ell^n}\hookrightarrow\mathbf G_m$. The comparison square uses
   `EtaleCohomology.bigSmall_natural` and naturality of
   `EtaleTate.restrictSheafifyIso`. Thus `EtaleTate.kummerObstruction_natural`
   holds for every scheme morphism in the indicated universe. For complex
   schemes `EtaleTate.stage_kummer_mem` preserves the Kummer image,
   and `EtaleTate.stage_kummer_zero` kills it on any source with
   $H^1(\mathbf G_m)=0$. These are statements about the image. They do
   not require a comparison of the specific boundary maps under pullback.
2. `EtaleLine.hyperplane_chart_zero` works for every map from the affine
   line to $L$ at every level. `EtaleLine.hyperplane_mem_lineKernel` proves
   $\eta_1\in K$ for the two-chart kernel $K$ of note 0091.
   [KummerChart](../../HodgeConjecture/Realization/Etale/KummerChart.lean)
   uses `EtaleLine.hyperplane_order` and `lineKernel_card` to give
   `kummerChart`, an additive equivalence taking $1$ to $\eta_1$.
   `range_kummerPair`, `range_signedKummer` and `signedKummer_iff`
   identify the images at the prime level.
3. [QuadricObstruction](../../HodgeConjecture/Realization/Etale/QuadricObstruction.lean)
   proves `chartZero_iff_obstruction`, namely $J_1=\ker b_1$.
   Here $b_n$ maps into $H^2(X_{\mathrm{ét}},\mathbf G_m)$ and has
   image the $\ell^n$-torsion by Kummer exactness. If an $\ell$-torsion
   class vanishes on the four planes, any lift through $b_1$ belongs to
   $J_1$ because $b_1$ is injective on the planes. The original class is
   zero. `detect_torsion` extends this joint detection to every
   $\ell^n$ by induction. Thus `chartZeroAt_iff_obstruction` and
   `chartZeroAt_iff_kummer` give $J_n=\ker b_n=\operatorname{im}\partial_{\ell^n}$.
   The four charts detect torsion. Triviality of that torsion remains open
   in Lean and is equivalent at the prime level to the entire surface
   estimate by `primeBound_iff_torsion_free`.
4. [KummerChartTower](../../HodgeConjecture/Realization/Etale/KummerChartTower.lean)
   bounds the size of the Kummer image by lifting representatives of
   $H^1(X_{\mathrm{ét}},\mathbf G_m)$ modulo $\ell$ one digit at a time.
   At most $(\ell^2)^n$ representatives suffice modulo $\ell^n$.
   The independent ruling pullbacks attain this bound by
   `QuadricEtale.kummerPair_injective`. See `chartCoordinates`,
   `chartZeroAt_card`, `chartZeroAt_iff_unique` and `signedKummerAt_iff`.
   The computation uses no finiteness of $B_n(X)$.

## Integral and rational kernels

Let $I(Y)=\varprojlim_n B_n(Y)$ and
$E(Y)=\mathbf Q_\ell\otimes_{\mathbf Z_\ell}I(Y)$. The family
$\widehat v=(v_n)_n$ maps to the class $v$ defined by `QuadricEtale.normalizedCycle ℓ`,
the value of `aVanishingCycle` on `EtaleLine.rationalHyperplane ℓ`.
Then

$$
 \ker d^*\cap\bigcap_{a,b}\ker j_{ab}^*
 =
 \begin{cases}
   \mathbf Z_\ell\widehat v & \text{in } I(X),\\
   \mathbf Q_\ell v & \text{in } E(X).
 \end{cases}
$$

[IntegralChartKernel](../../HodgeConjecture/Realization/Etale/IntegralChartKernel.lean)
proves `integral_signed_iff` with a unique integral coefficient.
`EtaleAdic.Tower.existsUnique_multiple` constructs this coefficient in
any tower where the chosen family's finite multiple maps are injective.
[ChartDenominators](../../HodgeConjecture/Realization/Etale/ChartDenominators.lean)
clears the diagonal and all four restrictions simultaneously. The integral
restrictions of an initial lift can be torsion. A finite product of their
annihilators kills them all. No torsion-freeness of the integral targets
is assumed.

[RationalChartKernel](../../HodgeConjecture/Realization/Etale/RationalChartKernel.lean)
proves `rational_signed_iff`. In particular the full rational line has
an exact single-chart criterion, `kernel_iff_rationalCorner`,

$$
 \ker(d^*:E(X)\to E(L))=\mathbf Q_\ell v
 \quad\Longleftrightarrow\quad
 \forall x\in E(X),\ d^*x=0\ \Longrightarrow\ j^*x=0.
$$

For sufficiency apply the test to $p_2^*a-p_1^*a$ and evaluate at a
constant coordinate to obtain vanishing on the first chart of $L$.
Then subtract $p_2^*d^*x$ for arbitrary $x$ and use chart exchange.
The reverse implication follows from vanishing of $v$ on the charts.
`normalized_vanishing_line_of_rationalCorner` also identifies
$\operatorname{im}(\tau^*-1)$ with the same nonzero line.

**Open target.** Prove `EtaleRuling.RationalCorner ℓ` for the smooth
complex quadric. This rational criterion bypasses the need for a
finite-coefficient size bound if the goal is only the rational kernel.
It does not assert the finite-coefficient bound or identify étale
diagonal restriction with degeneration to the cone.

## Verification

Run `LEAN_NUM_THREADS=1 make LAKE='lake --no-cache' check-quadric-specialization`
at the project root. The [audit](../QuadricSpecializationVerification.lean)
checks the dependence of `rational_signed_iff` on the integral lift,
denominator clearing, order of the Kummer class, chart membership,
obstruction naturality and torsion detection. It rejects dependencies
on `PrimeQuadricBound`, `SmallQuadricBound`, `QuadricBound` or `LineBound`.

On 2026-12-30 the complete Lean 4.35.0 target passed 327 layer checks,
a 5,103-job build, 65 examples, 1,204 distinct named declaration checks
and 14 proof-dependency checks. The seven new modules add 51 named
declarations to the audit. The permitted axioms were `propext`,
`Classical.choice` and `Quot.sound`. The [manuscript](../../paper/main.pdf)
built with `latexmk -pdf main.tex`. The argument is on page 70 and the
declaration table on pages 118–119 of this build.
