# Factor exchange and the Chow classes of toric vertices

Working note, 2026-12-25. This continues the
[fixed-family classification](0081-toric-fixed-vertices.md), checked in
[1ea3df2](https://github.com/what-social-construct/HodgeConjecture/commit/1ea3df226b42d1fe1926e758ca89541a003928fa)
and recorded in [498e951](https://github.com/what-social-construct/HodgeConjecture/commit/498e95155ec0d16aff077ba7c79920601a10e879).
The finite curves, their endpoint classes, and signed Chow exchange are in
[950fc10](https://github.com/what-social-construct/HodgeConjecture/commit/950fc107d8fd5012e984c0d15865584c66bfad0f).
The subsequent fixed-family transport criterion, Betti and Hodge
applications and expanded verification are at [0e1142f](https://github.com/what-social-construct/HodgeConjecture/commit/0e1142f8afe843ef45cd169d4316eef94b73dd25).

There are two different questions about the vertices. Can the support
move between them while remaining flip-fixed? Can one move a zero-cycle
between them by rational equivalence? On a connected parameter scheme
the first answer is no. For the complex toric variety the second answer
is yes, even for vertices with disjoint pairs of labels.

## Transport within the fixed locus

Write $T_I$ for the projective diagonal toric model, $\tau$ for its
transpose and $v_{ij}$ for the coordinate vertex with $i\ne j$. The
scheme identities are $\tau v_{ij}=v_{ji}$ and
$t_\chi\tau=\tau t_{\chi^{-1}}$ for a translation $t_\chi$. The first
holds over any field and the second is stated for fields in `Type`.

Let $I$ be finite with decidable equality and at least two labels. Fix
$p:Y\to\operatorname{Spec}\mathbf Q$ and an endomorphism $d$ over that
base. Let $f,g$ be flip-fixed families over $p$ with locally constant
ordered labels $s_f,s_g$. Then

$$
 \tau f=g d\quad\Longleftrightarrow\quad
 s_g(dy)=\operatorname{swap}(s_f(y))\quad\text{for all }y.
$$

This is equality of scheme maps, including for nonreduced $Y$. In
particular

$$
 (\exists f\text{ flip-fixed over }p,\ \tau f=f d)
 \iff
 (\exists C\subseteq Y\text{ clopen},\ d^{-1}C=Y\setminus C).
$$

For necessity order the labels and take the clopen set on which the
first label is smaller. For sufficiency put opposite labels on the two
pieces and glue. We need no involution assumption on $d$. If $d$ maps
even one point into its own connected component, self-transport is
impossible. This applies to a surviving signed probe because sign
independence identifies its assigned map with the reversed probe's map.
The support axioms by themselves still give no transport law.

See [DiagonalVertexTranspose](../../HodgeConjecture/Geometry/DiagonalVertexTranspose.lean)
for `vertexEval_gradedTranspose` and `vertex_transpose`, and
[ToricFixedExchange](../../HodgeConjecture/Realization/Chow/ToricFixedExchange.lean)
for `transpose_translation`, `transposeFamily`, `transposeFamily_labels`,
`transport_iff_swap`, `no_transport_of_component` and
`exists_transport_iff_clopen`.

## A curve through the actual vertices

The earlier [test curve](../TORIC_RESIDUES.md#an-explicit-test-in-degree-two)
uses one label. At zero the whole off-diagonal part of its row survives.
With three or more labels that point is not a single vertex. For
$i\ne j$ use instead the exposing functional of the ray $(i,j)$,
on the existing graded semigroup over $\mathbf C$,

$$
 h_{ij}(n,m)=2n+m_i-m_j.
$$

It is nonnegative, vanishes just on the exposed ray and satisfies
$h_{ij}(n,m)+h_{ij}(n,-m)=4n$. A monomial maps to $t^{h_{ij}(n,m)}$.
On the finite chart the three coordinates $(X_{ij},X_{ii},X_{ji})$
map to $(1,t^2,t^4)$. Inversion on the Laurent overlap and rescaling
by $t^{4n}$ in degree $n$ glue this chart to its transpose. We obtain

$$
 g_{ij}:\mathbf P^1_{\mathbf C}\to T_{I,\mathbf C},\qquad
 g_{ij}(0)=v_{ij},\qquad g_{ij}(\infty)=v_{ji},\qquad
 \tau g_{ij}=g_{ij}\operatorname{inv}.
$$

The endpoint identities hold as sections. The curves all agree at
$t=1$, where all entries are one. This point lies in the torus. The
curve therefore leaves the flip-fixed locus. Its inverse-parameter
symmetry cannot by itself identify the supports of two quotient classes.

The map on each affine chart into its target chart is finite. Composing
the chart ring map with the map from $\mathbf C[X]$ given by the
normalized diagonal entry yields the finite squaring map. This proves
local quasi-finiteness, including for two labels. For finite $I$ the
target is separated by projectivity. The glued source is proper by
the valuative criterion over **any field**. In a valuation ring one
can extend the parameter or its reciprocal. Uniqueness across the two
charts uses the Laurent gluing. Hence $g_{ij}$ is proper and locally
quasi-finite, so finite. No smoothness of $T_I$ is required.

- [DiagonalTestCurve](../../HodgeConjecture/Geometry/DiagonalTestCurve.lean)
  now shares `comp_chart`, `overlap_of_rescale` and `glueOpposites`
  with the new construction.
- [DiagonalVertexCurve](../../HodgeConjecture/Geometry/DiagonalVertexCurve.lean)
  constructs `height`, `height_transpose`, `powers`, `evaluate`,
  `evaluate_single`, `evaluate_forward`, `evaluate_reverse`,
  `evaluate_diagonal`, `evaluate_zero`, `chartMap`, `chartMap_over`,
  `overlap`, `curve`, `x_curve`, `y_curve`, `curve_over`, `zero_section`,
  `infinity_section`, `zero` and `infinity`.
- [ProjectiveLineProper](../../HodgeConjecture/Geometry/ProjectiveLineProper.lean)
  supplies `projectiveLine_isProper`.
  [DiagonalVertexCurveFinite](../../HodgeConjecture/Geometry/DiagonalVertexCurveFinite.lean)
  supplies `unitParameter`, `unit_ne_generic`, `unit_eq`, `evaluation_finite`,
  `chart_locallyQuasiFinite`, `curve_locallyQuasiFinite` and `curve_finite`.
- [ToricVertexTransport](../../HodgeConjecture/Realization/ToricVertexTransport.lean)
  checks `intertwines`, `analytic`, `analytic_swap`, `pullback_swap`
  and `pullback_negative`. In degree two the restriction to any of
  these curves kills a transpose-negative Betti class. Joint detection
  of toric cohomology by these curves is not assumed.

## What survives in rational Chow?

For a finite morphism $g:\mathbf P^1_{\mathbf C}\to Y$ over $\mathbf C$
with $Y$ Noetherian and locally of finite type over $\mathbf C$,
the coefficient of $[g(x)]$ in $g_*[x]$ is one for any closed point
$x$. Indeed $x$ is a section over the base and the residue degrees
multiply to one. The rational equivalence of two points on the glued
projective line therefore gives $[g(x)]=[g(y)]$ in $CH_0(Y)_{\mathbf Q}$.

Applying this to zero and one on each $g_{ij}$ proves

$$
 [v_{ij}]=[g_{ij}(1)]=[g_{ab}(1)]=[v_{ab}]\qquad(i\ne j,\ a\ne b).
$$

Call the common class $v$. This only computes the span of the vertices.
It makes no claim about generation of all of $CH_0$ or a degree map on
the entire toric variety.

For the finite split correspondence algebra $M$ over a field $K$ in
`Type`, extend $E_{ij}\mapsto[v_{ij}]$ for $i\ne j$ by zero on the
diagonal and by rational linearity. For this map $V$, Lean proves

$$
 V(x)=\operatorname{total}(x)v\quad(x\in R),\qquad
 V(C_{ij})=0,\qquad V(Q_{ij})=-2v.
$$

Here $R$ is the zero-diagonal subspace. The total is the existing
pushforward of the pair scheme to a point. Thus a vertex zero-cycle
can discard information carried by an alternating Betti class. On the
quadric, the existing comparison sends $C_{01}$ to the nonzero
difference of the ruling classes. It cannot factor through $V$ on
that probe before passage to a quotient.

- [ProjectiveLinePointTransport](../../HodgeConjecture/Realization/Chow/ProjectiveLinePointTransport.lean)
  proves `residueDegree_one`, `image_dimension_zero`, `pushforward_point`,
  `image_point_class_eq` and `endpoint_classes` using `reducedPointClass`.
  It uses `ProjectiveLineProjectedResidue.eq_degree_smul_infinity` and
  the existing finite Chow pushforward. The degree formula on the line
  lives in the Betti suite.
- [ToricVertexClasses](../../HodgeConjecture/Realization/Chow/ToricVertexClasses.lean)
  gives `grading`, `point`, `point_degree`, `vertexClass`, `vertexClass_eq`,
  `vertexClass_transpose`, `realize`, `realize_edge`, `realize_residual`,
  `realize_cubic` and `realize_quadratic`.

## The comparison that remains

For every subspace $U$ the signed selector $P_U$ commutes with reversal
$\sigma$ and the label flips. On the split scheme of ordered pairs
the representing correspondence is fixed under simultaneous exchange
of the two input labels and the two output labels. This is an equality
for actual flat pullback. [ToricSignedExchange](../../HodgeConjecture/Realization/Chow/ToricSignedExchange.lean)
checks `signedProjection_reverseMap`, `signedProjection_flip`,
`pairExchange`, `pairActionEquiv_exchange`, `pairExchange_fixed_iff`
and `pairExchange_signedCorrespondence`.

Use the [previous notation and hypotheses](0081-toric-fixed-vertices.md#the-comparison-square)
for $f:X\to\operatorname{Spec}\mathbf C$ smooth of relative dimension $d$,
the Hodge space $E$ in rational Betti cohomology $H$ of degree $2p$,
the comparison $L:M\to H$ and stable $U=R\cap L^{-1}E$. If a linear
$T:H\to H$ satisfies $L\sigma x=TLx$ on $U$, there is a section $r$
of the filtration readings on $L(R)$ such that

$$
 (1-rw)L\sigma x=T(1-rw)Lx\qquad(x\in R).
$$

This is `GeometricHodge.corrected_reversal`. No transport off $U$ is
needed as an input.

For `GeometricHodge.at_iff_vertex_transfer` assume also $X$ Noetherian
and $f$ locally of finite type. Put $A=\operatorname{im}\mathrm{cl}$
for the proposed rational Chow realization in codimension $p$. Suppose
$B\subseteq A\cap E$ and $E\subseteq B+L(R)$. Choose any two distinct
reference labels. Supply a linear $P:CH_0(T_{I,\mathbf C})_{\mathbf Q}\to H$
and the comparison

$$
 Lx-P(Vx)\in A
 \quad\text{for } x\in\{Q_{ij},C_{ij}\mid i\ne j\}\text{ with }Lx\in E.
$$

Then the target at this $(X,p)$ satisfies

$$
 E\subseteq A
 \iff
 \bigl((\exists i\ne j,\ LQ_{ij}\in E)\ \Longrightarrow\ P(v)\in A\bigr).
$$

**Where the difficulty moved.** On a selected cubic the comparison is
already the assertion that $LC_{ij}$ is algebraic. On selected quadratics
it asserts that their images modulo $A$ all equal $-2P(v)$ modulo $A$.
The vertex calculation alone supplies neither statement on an arbitrary
$X$. The smallest useful next input for the alternating part is a Chow
lift on $X$ of the difference of the two ordered realizations whenever
that difference has Hodge type. For the symmetric part one still needs
a geometric transfer and, if a quadratic is selected, one algebraic lift
of the transferred vertex.

## Verification

Run `LEAN_NUM_THREADS=1 make LAKE='lake --no-cache' check-toric-fixed`
at the repository root. The [suite](../ToricFixedVerification.lean)
includes the two-label finite curve, equality for two disjoint ordered
pairs on four labels, exchange invariance for the selector of a
nonstable subspace, and the nonfactorization test on the quadric.

The Lean 4.35.0 run passed all 223 import checks, the 5,303-job build,
and ten examples. It audited 108 named declarations, including the
69 new entries, against `propext`, `Classical.choice` and `Quot.sound`.
The original `Realization/ToricCurveSign.lean` also passed a separate
Lean check after the common gluing code changed.
