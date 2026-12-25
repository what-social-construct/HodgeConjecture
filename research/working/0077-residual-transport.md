# Which projected cycles account for a specialization kernel?

Working note, 2026-12-24. Based on Hodge revision
[d7bb5b9](https://github.com/what-social-construct/HodgeConjecture/commit/d7bb5b96ab00ded50047f6a269145e2462b90943),
which records [transport of the two rulings](0076-quadric-ruling-transport.md).
The checked Lean declarations are in [1ea3df2](https://github.com/what-social-construct/HodgeConjecture/commit/1ea3df226b42d1fe1926e758ca89541a003928fa).
It suffices to realize the projected summand. No choice of a common
basis is needed.

## The general criterion

Let $A,V,W$ be left modules over a ring. Fix linear maps
$c:A\to V$, $s:V\to W$, $P:A\to A$, $Q:V\to V$ with $Q^2=Q$ and
$cP=Qc$. In the application $c=\mathrm{cl}$ and $s$ is specialization.
Write $E=\operatorname{im}Q$, $B=\operatorname{im}c$ and
$D=\operatorname{im}P$. In
[`ResidualTransport`](../../HodgeConjecture/LinearAlgebra/ResidualTransport.lean)
the comparison is

$$
c(D)=E\cap B.
$$

Indeed, the square puts $c(D)$ in both submodules. Conversely, for
$v=c(a)\in E$ one has $c(Pa)=Qv=v$. The projected lift works even
if $P$ is not known to be idempotent. The following tests separate the
two equalities in the proposed chain.

| Lean declaration | Exact result |
| --- | --- |
| `map_range` | $c(D)=E\cap B$ |
| `ker_eq_range_iff` | $\ker s=E$ iff $sQ=0$ and $s$ is injective on $\ker Q$. Only $Q^2=Q$ is used. |
| `range_eq_map_iff` | $E=c(D)$ iff $E\subseteq B$ |
| `range_eq_map_iff_sup` | $E=c(D)$ iff $B+\ker Q=V$. This uses only the square. |
| `vanishing_iff` | $\ker s=E=c(D)$ iff $sQ=0$, $s$ is injective on $\ker Q$, and $E\subseteq B$ |
| `ker_eq_map_iff` | Given $\ker s=E$, one has $\ker s=c(D)$ iff $\pi_B Q=0$, where $\pi_B:V\to V/B$ |
| `onRange`, `onRange_surjective_iff` | The restriction $c_D:D\to E$ is onto iff $E\subseteq B$. |
| `onRange_injective_iff` | $c_D$ is injective iff $D\cap\ker c=0$. Only the square is used. |
| `quotientEquiv`, `equiv` | Under coverage, $D/\ker c_D\simeq E$. Under coverage and injectivity on $D$, $c_D$ gives $D\simeq E$. |

For the specialization test, if $sx=0$ and $sQ=0$, then $x-Qx$
belongs to both kernels. Injectivity on $\ker Q$ forces $x=Qx$.
For the realization test it suffices to match every $v$ by a cycle
modulo $\ker Q$. This gives a precise target for the
[residual probes](0075-residual-probes.md). The equation $\pi_B Q=0$
says that every projected class is algebraic. It does not assert that
$s$ and $\pi_B$ have the same kernel.

## Both inclusions from a cover

Now let $J\subseteq V$ be a target, $B=\operatorname{im}c$ and $D'$ a
proposed residual image. Write $\pi:V\to V/B$. The general tests
`map_mkQ_le_iff` and `map_mkQ_eq_iff` give

$$
\pi J\subseteq\pi D'\iff J\subseteq B+D',\qquad
\pi J=\pi D'\iff
(J\subseteq B+D'\ \land\ D'\subseteq B+J).
$$

With just the first inclusion, `le_iff_inf_le_of_cover` gives
$J\subseteq B$ iff $D'\cap(B+J)\subseteq B$. With both inclusions,
`le_iff_of_mutual_cover` gives $J\subseteq B$ iff $D'\subseteq B$.
For the usual cycle type inclusion $B\subseteq J$, the modular law
(`cover_iff_eq_sup_inf`) gives the sharper statement

$$
J\subseteq B+D'\quad\Longleftrightarrow\quad J=B+(D'\cap J).
$$

Indeed, for $x\in J$ write $x=b+y$ using coverage. Then $y=x-b\in J$.
Both summands on the right lie in $J$. The equality implies coverage by inclusion. The summands may overlap.

For a finite split comparison let $R$ be the off-diagonal Chow subspace
and $D'=L(R)$. The [split lemmas](../../HodgeConjecture/Realization/Chow/ResidualCoverage.lean)
`covers_iff_map_le` and `map_eq_obstruction_iff` express the quotient tests
using the existing `Covers` and `obstruction`. With $B\subseteq J$,
`covers_iff_eq_sup` replaces $D'\cap J$ by $L(R\cap L^{-1}J)$.
Under coverage, `le_range_iff_on_target` tests $\pi L(x)=0$ for all
$x\in R$ such that $L(x)\in J$. This includes linear combinations of
edges whose individual images lie outside $J$. With the reverse cover,
`le_range_iff_vanishes_of_covers` gives the unrestricted ordered-edge test.

The [geometric bridge](../../HodgeConjecture/Realization/GeometricHodgeBridge.lean)
instantiates these two criteria as `at_iff_residual_on_hodge` and
`at_iff_offDiagonal_vanishing` for the independently defined Hodge target.

### A family of degeneration maps

Take $D'=\sum_i\ker s_i$ with all $s_i$ defined on $V$. The codomains
may vary. Assume $J\subseteq B+D'$, $\ker s_i\subseteq B+J$ for each $i$,
$\ker s_i=\operatorname{im}Q_i$, $Q_i^2=Q_i$ and $cP_i=Q_i c$. Then
`le_range_iff_projected_kernels` gives

$$
J\subseteq B\quad\Longleftrightarrow\quad
\forall i,\quad\ker s_i=c(\operatorname{im}P_i).
$$

`at_iff_projected_kernels` gives this for `GeometricHodge.At`. The family
may be infinite or empty. With no indices, coverage already requires
$J\subseteq B$. If only the forward cover is known, intersect the **sum**
with $B+J$. Testing each intersection separately can miss cancellations.
For instance take $B=0$, $V=\mathbf Q^2$, $J=\mathbf Q(1,1)$ and kernels
the two coordinate axes. Each axis intersects $J$ trivially but their
sum contains $J$. The reverse cover fails in this example.

## The smooth quadric and its cone

Take $X=\mathbf P^1_{\mathbf C}\times\mathbf P^1_{\mathbf C}$,
$A=\mathrm{CH}_1(X)_{\mathbf Q}$ and $V=H^2(X,\mathbf Q)$ in singular
cohomology. Write $H$ and $V_0$ for the horizontal and vertical zero
fibers. The cycle map is the existing product realization
`ordinaryChowCycleClass` normalized on the two fibers. For the factor
swap $\tau$ take $P=(1-\tau_*)/2$ on Chow and $Q=(1-\tau^*)/2$ on Betti
cohomology. The source action is the scheme pushforward
`QuadricRulingPush.push`.

In [`QuadricResidualTransport`](../../HodgeConjecture/Realization/Betti/QuadricResidualTransport.lean),
`alg_idempotent`, `square` and `alg_range` establish $P^2=P$, $cP=Qc$
and $D=\mathbf Q([H]-[V_0])$. The graph $\Gamma$ of complex conjugation
gives the test $t_\Gamma$. The one-chart calculation
`QuadricResidualProbe.chow` supplies

$$
c\!\left(-\tfrac12 t_\Gamma(z)([H]-[V_0])\right)=Qz .
$$

Thus `coverage` and `betti_image` give $E=c(D)$. The value
$t_\Gamma(c([H]-[V_0]))=-2$ proves `faithful` on $D$. The equivalence
`bettiEquiv` restricts the cycle map (`bettiEquiv_apply`), with the
displayed lift as inverse for $z\in E$ (`bettiEquiv_symm`).

Let $r$ be the established ruling identification from $H^2(X)$ to
$H_2(X)$, and let $\mathrm{sp}:H_2(X)\to H_2(X_0)$ be the singular
pushforward of the contraction to the cone. The two checked conclusions
keep their domains explicit.

| Declaration | Equality |
| --- | --- |
| `specialize_comparison` | $\ker(\mathrm{sp}\circ r)=\operatorname{im}Q=c(D)$ |
| `sp_comparison` | $\ker\mathrm{sp}=\operatorname{im}((1-T)/2)=(r\circ c)(D)$ for homological monodromy $T$ |

The proof of [`QuadricSpecialization.sp_kernel`](../../HodgeConjecture/Realization/Betti/QuadricSpecialization.lean)
now obtains the geometric line directly. If $\mathrm{sp}(x)=0$, the
class $z-t_\Gamma(z)c([V_0])$ descends to the cone since
$t_\Gamma(c([V_0]))=1$. Evaluating on $x$ gives
$\langle z,x\rangle=t_\Gamma(z)\langle c([V_0]),x\rangle$ for every
$z$. Duality identifies $x$ with that scalar times the graph sphere,
which the contraction kills.

The identification $r$ and the monodromy comparison still use the
ambient cohomology calculation. The construction of $c$ uses the
two-generator presentation on Chow. The symmetric sum of the rulings
is algebraic and survives specialization. Only the alternating line of
the two-sheet residual plane vanishes. For a new family one must construct compatible
operators, identify the specialization kernel and produce algebraic lifts
there. To deduce Hodge coverage one would also need to show that these
summands together with known algebraic classes cover the target Hodge
classes.

### Restricting or projecting the two-sheet comparison

Let $L$ be `QuadricRulingRepresentatives.betti`. The original cover holds
for every proposed cycle map. Using the zero map as a test gives
$J=L(R\cap L^{-1}J)$ for every subspace $J$ (`restricted_image`).
With $J=\ker(\mathrm{sp}\circ r)$, `alternating_source` and
`projected_image` give

$$
R\cap L^{-1}J=\mathbf Q(E_{01}-E_{10}),\qquad
L(R\cap L^{-1}J)=J=QL(R).
$$

For any proposed cycle map, `kernel_iff_vanishes` identifies $J\subseteq B$
with vanishing of the ordered edges after applying $QL$ modulo $B$.
The symmetric quadratic class witnesses $L(R)\nsubseteq J$
(`full_not_le_kernel`). The passage to the projected comparison matters
even though the full plane covers $J$.

## Verification

Run `LEAN_NUM_THREADS=1 make LAKE='lake --no-cache' check-quadric-specialization`
from the repository root. The [focused checks](../QuadricSpecializationVerification.lean)
include a model with a proper cycle image and nonzero kernel where both
equalities hold, and a commuting zero map where coverage fails.

The dependency checks inspect private proof bodies for `sp_kernel`,
`betti_image` and `bettiEquiv_symm`. They require the indicated geometric
or chart inputs and exclude the listed ambient spanning lemmas, global
cycle-map injectivity and surjectivity, and the ruling equivalence.
The two final comparison statements use that equivalence. This target
is independent of the optional Galois package.

On Lean 4.35.0 the quadric run passed 208 layer checks, the 4,446-job
build, 15 regression examples, all 576 named axiom audits and all three
dependency checks. The [geometric target suite](../GeometricHodgeVerification.lean)
passed nine examples and 119 named axiom audits. Its build and test
commands are in [the target bridge](../TARGET_BRIDGE.md#verification).
The allowed axioms are `propext`,
`Classical.choice` and `Quot.sound`.
