# Lifting alternating differences by exchange

Working note, 2026-12-26. This continues [the vertex comparison](0082-vertex-transport.md).
The base commit is [950fc10](https://github.com/what-social-construct/HodgeConjecture/commit/950fc107d8fd5012e984c0d15865584c66bfad0f).
The transport results following that commit and the results here are at [0e1142f](https://github.com/what-social-construct/HodgeConjecture/commit/0e1142f8afe843ef45cd169d4316eef94b73dd25).

The ordered toric vertices all represent one zero-cycle class. As a result
the vertex realization sends every $C_{ij}=E_{ji}-E_{ij}$ to zero.
On the quadric the corresponding Betti class is nonzero. To compare these
realizations modulo algebraic classes, we need a representative of the
**difference** on the target. It suffices to match the reading of the difference
with that of a class whose exchange is also algebraic, provided the
reading detects the part moved by exchange and the difference is
anti-invariant modulo the algebraic image.

## The correspondence on the source

Fix a field $K$ and a finite label type $I$ with decidable equality in
the same universe. Put $M=$ `SplitChowCorrespondence.EndAlgebra K I`,
the rational Chow algebra of split correspondences, and let $R$ be its
zero-diagonal subspace. Write $\sigma$ for factor exchange and $P_U$ for
the earlier selector of signed lines contained in a subspace $U\le M$.

[The alternating projector](../../HodgeConjecture/Realization/Chow/ToricAlternatingProjector.lean)
is a Chow correspondence on the split scheme of ordered pairs. It acts by

$$
 A_U=\tfrac12(1-\sigma)P_U,\qquad
 A_U(E_{ij})=-\tfrac12\,\mathbf 1_{C_{ij}\in U}\,C_{ij}\quad(i\ne j).
$$

It kills diagonal edges and quadratics. It is idempotent under convolution
and fixed by simultaneous reversal of the input and output pairs. Its
image for arbitrary $U$ is the span of the selected cubics. If
$U\le R$ is stable under flips and reversal, this image equals
$U\cap\ker(1+\sigma)$. The formula also works with fewer than two labels.
See `SplitResidualProbes.alternatingCorrespondence_idempotent`,
`pairExchange_alternatingCorrespondence`, `range_alternatingProjection`
and `range_alternatingProjection_of_stable`.

## An exact test on the target

Let $\mathrm{cl}:Z\to H$, $T:H\to H$ and $w:H\to W$ be rational
linear maps. Fix $D\le H$ and assume

$$
 y\in D,\quad wy=0\quad\Longrightarrow\quad Ty=y.
$$

Define the subspace of available readings by

$$
 S=\{w(\mathrm{cl}\,a)\mid a,b\in Z,
          \mathrm{cl}\,a\in D,\ \mathrm{cl}\,b=T(\mathrm{cl}\,a)\}.
$$

No global action on $Z$, involutivity of $T$ or injectivity of $\mathrm{cl}$
is required. If $x\in D$ and $x+Tx\in\operatorname{im}\mathrm{cl}$, then

$$
 x\in\operatorname{im}\mathrm{cl}\quad\Longleftrightarrow\quad wx\in S.
$$

Indeed, $wx=w(\mathrm{cl}\,a)$ makes $x-\mathrm{cl}\,a$ fixed. Thus
$(a-b)/2$ realizes $(x-Tx)/2$. Add $c/2$ if $\mathrm{cl}\,c=x+Tx$.
Conversely, if $\mathrm{cl}\,a=x$, take $b=c-a$. A single linear choice
$s:W\to Z$ realizing $(x-Tx)/2$ from $wx$ works for all $x\in D$ with
$wx\in S$. This choice need not be unique. See
[ExchangeReadings](../../HodgeConjecture/LinearAlgebra/ExchangeReadings.lean),
`realize_pair`, `add_half_defect`, `negative_mod_iff` and `exists_lift`.

With one scalar reading $\ell$ and one pair satisfying the equations
above and $\ell(\mathrm{cl}\,a)\ne0$, the sign component has the
explicit lift `onePair`

$$
 z(x)=\frac{\ell(x)}{2\ell(\mathrm{cl}\,a)}(a-b).
$$

In particular $Tx=-x$ gives $\mathrm{cl}\,z(x)=x$. The scalar hypothesis
is restrictive. On the anti-invariant subspace in $D$, detection forces
$\ell$ to be injective, so that subspace has dimension at most one.
The vector-valued test accommodates more directions.

For a comparison $L:M\to H$, suppose each selected $x=LC_{ij}$ belongs to
$D$ and $Tx=-x$. Intertwining reversal on $U$ suffices for the latter.
[The comparison](../../HodgeConjecture/Realization/Chow/ToricAlternatingLift.lean)
checks `SplitResidualProbes.exists_lift_alternating_iff`

$$
 \bigl(\exists s:W\to Z\text{ linear},
        \mathrm{cl}\,s\,wLA_U=LA_U\bigr)
 \quad\Longleftrightarrow\quad
 wLC_{ij}\in S\quad\text{for all selected cubics}.
$$

`onePair_alternating` supplies the lift with the scalar formula.
Neither ordered edge needs an algebraic representative. The examples
in the verification suite include two vectors outside the algebraic
image whose difference lifts. They also show that omitting detection
allows a nonzero matching reading on a class outside the image.

## Hodge application

Use the hypotheses of [the signed-probe criterion](0081-toric-fixed-vertices.md#the-comparison-square).
Let $f:X\to\operatorname{Spec}\mathbf C$ be smooth of relative dimension
$d$, with $X$ Noetherian and $f$ locally of finite type. Take $p\in\mathbf N$,
$Z=CH_{d-p}(X)_{\mathbf Q}$, $H$ the rational Betti group in degree $2p$,
$E$ the specified Hodge subspace, $A=\operatorname{im}\mathrm{cl}$ for
a proposed cycle map, and $L:M\to H$. Here $K,I$ are in `Type`.
Assume $U=R\cap L^{-1}E$ is stable under flips and reversal,
$B\le A\cap E$ and $E\le B+L(R)$. A signed probe is selected when its
indices differ and its image has Hodge type.

Assume detection on $D$. Require $x\in D$ and $x+Tx\in A$ only for
selected $x=LC_{ij}$. In
[ToricAlternatingHodge](../../HodgeConjecture/Realization/ToricAlternatingHodge.lean)
the following declarations are in `GeometricHodge`.

* `at_iff_quadratic_and_readings` gives $E\le A$ exactly when every
  selected quadratic maps into $A$ and every selected cubic reading
  belongs to $S$.
* `at_iff_quadratic_and_alternating_lift` assumes $Tx=-x$ on those
  cubics. The same equivalence then holds with the single linear lift
  of $LA_U$ in place of the reading condition.
* `at_iff_vertex_of_onePair` uses the scalar sample above, allowing
  $x+Tx\in A$. Fix $u\ne v$ and supply
  $P:CH_0(T_{I,\mathbf C})_{\mathbf Q}\to H$. For selected quadratics
  alone, assume $LQ_{ij}-P(VQ_{ij})\in A$, where $V$ is vertex realization.
  Then

$$
 E\le A\quad\Longleftrightarrow\quad
 \bigl((\exists i,j,\ i\ne j\ \land\ LQ_{ij}\in E)\ \Longrightarrow\ P([v_{uv}])\in A\bigr).
$$

## Check on the smooth quadric

On $\mathbf P^1\times\mathbf P^1$, use the conjugation graph reading,
factor exchange, and the whole rational $H^2$ as $D$. Detection follows
from the chart calculation `QuadricResidualProbe.sign_from_chart`.
Take $Z$ to be raw rational one-cycles and compose the ordinary Chow
class map with the Betti realization. Let $a$ be the vertical zero fiber
and $b$ its scheme pushforward under exchange. The reading of $a$ is
$1$ and that of $LC_{01}$ is $-2$. Hence $z(LC_{01})=b-a$, with Chow
class `signedRulings`.

[QuadricAlternatingLift](../../HodgeConjecture/Realization/Betti/QuadricAlternatingLift.lean)
checks `vertical_reading`, `vertical_exchange`, `detect`, `realize_representative`,
`representative_push`, `representative_cubic` and `cubic_class`.
For **any** subspace $U$ of the two-label space and any input $y$,
`representative_alternating` proves equality of $z(LA_Uy)$ with the
[existing raw representative](0076-quadric-ruling-transport.md) of
$A_Uy$. This comparison uses uniqueness within the span of the
two chosen fibers. It asserts no uniqueness among all raw cycles.

## Remaining geometry

For general $X$ the decomposition supplies neither a detecting reading
nor the exchange samples. The smallest local input for exact reversal
is to construct a geometric reading $w$ on a subspace containing the
selected differences and proposed samples, and prove
$D\cap\ker w\subseteq\ker(1-T)$. One must also match the selected
readings with algebraic samples. Under exact reversal the defect is zero,
so no further representative is needed for it. The construction of $L$,
its stability and coverage, the symmetric transfer, and the general
geometric cycle map and Hodge comparison remain independent obligations.

## Verification

Run `LEAN_NUM_THREADS=1 make LAKE='lake --no-cache' check-toric-fixed`
at the repository root. Lean 4.35.0 passed 228 import checks, the
5,308-job build, and all 15 examples. The
[verification file](../ToricFixedVerification.lean) lists all 157
audited declarations, including the 49 new public definitions and
theorems. The audit permits only `propext`, `Classical.choice` and
`Quot.sound`.
