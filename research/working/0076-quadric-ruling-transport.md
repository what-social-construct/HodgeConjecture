# Transporting the two rulings before taking the obstruction quotient

Working note, 2026-12-24. This continues [the quadric specialization](0074-quadric-specialization.md)
and [the two-sheet comparison](0075-residual-probes.md). The setup uses
$X=\mathbf P^1_{\mathbf C}\times\mathbf P^1_{\mathbf C}$, rational coefficients,
the zero fibers $V=\{0\}\times\mathbf P^1$ and $H=\mathbf P^1\times\{0\}$,
and their union $F=V\cup H$. We choose the source of $E_{01}$ to label
$V$ and the source of $E_{10}$ to label $H$, following `sheetClasses`.
Switching that convention reverses the sign of the alternating generator.

## The comparison

Write $R$ for the kernel of restriction to the diagonal in the split Chow
group of ordered pairs on $I=\{0,1\}$. Write $r$ for intersection with
the unequal-pair cycle. On this two-sheet scheme the inverse of the source
projection on unequal pairs sends $i$ to $(i,1-i)$. Their proper
pushforwards $p$ (after applying $r$) and $j$ satisfy

$$
jp=r,\qquad pj=1.
$$

[`graphPush_source` and `source_graphPush`](../../HodgeConjecture/Realization/Betti/QuadricRulingRepresentatives.lean)
give this on the actual split Chow groups. For
$x=aE_{01}+bE_{10}\in R$, the coefficients of $p(x)$ are $(a,b)$.
The same two coefficients define the following three linear equivalences.

| Target | Image of $x$ | Lean declaration in `QuadricRulingRepresentatives` |
| --- | --- | --- |
| $\mathrm{CH}_1(X)_{\mathbf Q}$ | $a[V]+b[H]$ | `chowEquiv` |
| $H^2_F(X,\mathbf Q)$ | $a u_V+b u_H$ | `liftEquiv` |
| $H^2(X,\mathbf Q)$ | $a v+b h$ | `bettiEquiv` |

Here $u_V,u_H$ are the Thom lifts extended to $F$, and $v,h$ are the
two projection classes. Applying the product cycle map or forgetting
support gives the same class (`chow_square`, `supported_square`).
The Betti construction uses the split degree-zero cycle map, proper
transfer along the first projection and `sheetClasses` (`betti_transfer`).
Its surjectivity uses the topological spanning computation for the product.
In particular, `QuadricRulingTransport.covers` establishes coverage of
all of $H^2$ for **any** proposed algebraic image. The explicit cycle
witnesses give `zero_obstruction` for the product's established cycle map.

## Geometric transport

Let $\sigma$ simultaneously exchange the two sheet labels and let
$\tau$ exchange the two factors of $X$. The source map $\sigma$ is
flat pullback on pair Chow classes and equals conjugation by the
transposition correspondence under convolution. It agrees with reversing
the ordered pair on $R$. On the diagonal it interchanges the two points
while reversal fixes them
([`exchange_convolution`, `exchange_eq_reversePair`, `exchange_ne_reversePair`](../../HodgeConjecture/Realization/Betti/QuadricSheetExchange.lean)).

Define $Z(x)=aV+bH$ as a rational cycle. The [scheme calculation](../../HodgeConjecture/Realization/Betti/QuadricRulingPush.lean)
exchanges the two fiber ideals over each point closure, then computes
the pushforward on the fundamental cycles. It yields `push_cycleSection`
before rational equivalence and `push_eq_swapChow` on the quotient.
The [four comparisons](../../HodgeConjecture/Realization/Betti/QuadricRulingTransport.lean)
are `cycle_exchange`, `chow_exchange`, `lift_exchange` and `betti_exchange`.

$$
Z(\sigma x)=\tau_*Z(x),\quad
[Z(\sigma x)]=\tau_*[Z(x)],\quad
u(\sigma x)=\tau^*u(x),\quad
L(\sigma x)=\tau^*L(x).
$$

They hold for all pair classes after applying $r$. The class in Chow and
the lift in $H^2_F$ are unique. Uniqueness of a raw cycle applies only
in the span of the two selected fibers (`cycle_unique`).

## Detection and specialization

With $Q=-(E_{01}+E_{10})$ and $C=E_{10}-E_{01}$ the results read as follows.
Specialization means applying the ruling identification with homology
and then pushing along the contraction to the cone.

| Probe | Chow representative | Conjugation graph test | Specialization |
| --- | --- | ---: | --- |
| $Q$ | $-V-H$ | $0$ | nonzero |
| $C$ | $H-V$ | $-2$ | zero |

The cubic gives the vanishing cycle (`cubic_vanishing_cycle`). On the
whole plane, `specialization_iff_alternating` says
$\operatorname{sp}(\operatorname{rulings}(Lx))=0$ iff $x^t=-x$.
Both probes are already algebraic on the smooth fiber.

The earlier map `QuadricComparison.tests` has a different purpose.
Its residual part realizes to twice the alternating projector
(`betti_graph_residual`). Recovering the symmetric part needs the
diagonal reading too. For $t_\Delta$ and $t_\Gamma$ the diagonal and
conjugation-graph tests, `fromGraphs` gives the inverse

$$
D(z)=\tfrac12\bigl[t_\Delta(z)(E_{01}+E_{10})
                     +t_\Gamma(z)(E_{01}-E_{10})\bigr].
$$

Lean checks $L(D(z))=z$ and $D(L(x))=r(x)$ (`realize_fromGraphs`,
`fromGraphs_betti`). Moreover $Z(D(z))$ agrees with the original
`fiberCycle z` as a raw cycle (`cycle_fromGraphs`).

## Scope and verification

This example constructs transport using the two known algebraic rulings
and the actual symmetry of the product. The support $F$ lies on $X$.
The [toric exclusion criterion](../TORIC_RESIDUES.md#constructing-and-testing-deck-transport)
requires a different assignment on nonzero classes modulo the cycle
image. That quotient is zero here. A useful next test is to match
the graph reading on a vanishing summand by a family of cycles without
first assuming an algebraic basis of the whole smooth fiber. General
Hodge coverage and construction of the geometric cycle map remain open.

Run `LEAN_NUM_THREADS=1 make check-quadric-specialization` from the
repository root. The [focused audit](../QuadricSpecializationVerification.lean)
includes 109 public declarations from the four new modules, alongside
the 434 earlier declarations. It checks the axiom allowlist `propext`,
`Classical.choice` and `Quot.sound`. The local run passed all 206 layer
checks, the 4,440-job Lake build, nine regression examples and the
543 declaration audits with Lean 4.35.0. These local changes are based
on Hodge revision `18ba310a4429461e4117ff88ba5443ac3ce6b448`. No
external Galois package is required by this target.
