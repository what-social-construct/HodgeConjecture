# Can a measurement exclude a hidden residual class?

Working note, 2026-12-23. The [quadric calculation](0074-quadric-specialization.md)
suggests a question about an operator. Given a symmetry, which part of
cohomology can we recognize by taking measurements? When does that let
us construct an algebraic representative?

## The exact exclusion criterion

Let $V,W$ be vector spaces over a field, $P$ an endomorphism of $V$,
$E=\mathrm{im}(P)$, $L:V\to W$ linear, and $A\subset V$ a linear
subspace. In the intended application $P$ is a residual projector and
$A$ is the image of a cycle realization. The obstruction to detecting
all of $E$ is

$$
B=E\cap\ker L.
$$

[ResidualExclusion.realization_iff](../GaloisResidual/GaloisResidual/Exclusion.lean)
proves
$$
E\subseteq A\quad\Longleftrightarrow\quad
L(E)\subseteq L(E\cap A)\quad\text{and}\quad B\subseteq A .
$$

Indeed, match a reading of $x\in E$ by a witness $y\in E\cap A$.
Then $x-y\in B$. The intersection $E\cap A$ matters. A witness
elsewhere in $V$ with the same reading need not identify a residual
class. Neither implication requires a basis or finite dimensionality.

If $P^2=P$, `equal_outputs` proves $B=0$ iff
$L(Px)=L(Py)$ is equivalent to $y-x\in\mathrm{im}(1-P)$ for all $x,y$.
This uses the imported `ProjectorReadout.projector_eq_iff_sub_mem_complement`.
It gives a precise interpretation of off-diagonal exclusion.

There is a useful symmetry test. Let a monoid $G$ act linearly by $S_g$
commuting with $P$. Replace $L$ by the family
$x\mapsto(g\mapsto L(S_gx))$. Its kernel inside $E$ is stable. If the
only stable subspaces of $E$ are zero and $E$ itself, one nonzero
reading on $E$ forces the family to separate all of $E$
(`blind_stable`, `orbit_separates`). This is conditional on the stated
irreducibility. It imposes no equivariance assumption on the original
measurement. A single untranslated reading can still have a kernel.

## Start with the full residual

The [optional local package](../GaloisResidual/README.md) imports the
finite separable collision decomposition of *Galois Obstruction Theory*.
For a finite separable extension $L/K$ put $C=L\otimes_K L$, let
$\mu:C\to L$ be multiplication and let $q:C\to D$ be the quotient by
the annihilator of $\ker\mu$. In this section $L$ denotes a field.
The imported isomorphism is $\Phi=(\mu,q): C\simeq L\times D$.
The first construction is
$$
r=\Phi^{-1}(0,1),\qquad rC=\ker\mu\simeq D .
$$
Multiplication by $r$ gives extension by zero after restriction to
the residual. For any finite Galois splitting field $N/K$ equipped with
an embedding $L\hookrightarrow N$, two elements of $rC$ are equal iff
their evaluations agree for every unequal pair of $K$-embeddings
$L\rightrightarrows N$. This also handles a singleton sheet set and
zero residual. See [Intrinsic](../GaloisResidual/GaloisResidual/Intrinsic.lean)
and [OffDiagonal](../GaloisResidual/GaloisResidual/OffDiagonal.lean),
in particular `residual_action`, `offEquiv`, `extend_restrict`,
`quotient_eq_iff`, `off_ext_iff`, `off_ext` and `off_subsingleton`.

### Products of differences

Set $d(x)=x\otimes1-1\otimes x$ and let $\tau$ exchange the factors.
When $2\ne0$ in $K$, the following are subspaces **over $K$**.
$$
\begin{aligned}
(rC)^+&=\mathrm{span}_K\{d(x)d(y)\},\\
(rC)^-&=\mathrm{span}_K\{d(x)d(y)d(z)\},\\
rC&=(rC)^+\oplus(rC)^- .
\end{aligned}
$$
The signs refer to $\tau$. For the first equality, correct
$w+\tau w$ by subtracting the two placements of $\mu(w)$.
On a pure tensor the result is $-d(x)d(y)$. For the second, put
$s(x)=x\otimes1+1\otimes x$. Both $rs(x)$ and $rs(y)$ belong to the
fixed residual. The identity
$$
2r(x\otimes y-y\otimes x)=d(x)\,rs(y)-d(y)\,rs(x)
$$
then gives the alternating span by tensor induction. See
[Quadratic](../GaloisResidual/GaloisResidual/Quadratic.lean) and
[Cubic](../GaloisResidual/GaloisResidual/Cubic.lean), especially
`quadratic_iff`, `cubic_iff`, `residual_generation` and
`residual_disjoint`. The quadratic characterization alone also holds
for field extensions without the finiteness or separability hypotheses.

### An explicit finite split Chow calculation

Let $I$ be any finite sheet set over a field with rational Chow
coefficients. For the two projections on ordered pairs take
$d_i=p_1^*[i]-p_2^*[i]$. Products in this paragraph are **local
intersections**. For $i\ne j$ and the ordered point class $E_{ij}$,
$$
d_i d_j=-(E_{ij}+E_{ji}),\qquad
d_i^2 d_j=E_{ji}-E_{ij},\qquad
E_{ij}=-\tfrac12(d_i d_j+d_i^2d_j).
$$
Consequently the kernel of restriction to the diagonal is exactly the
smallest linear subspace containing these differences and closed under
local intersection. On three distinct sheets the signed sum of entries
around a triangle kills every linear and quadratic probe but takes value
one on a single directed edge. **Degree three is sharp** for these
generators with at least three sheets. Empty and singleton sets give zero.
These statements are in
[SplitResidualProbes](../../HodgeConjecture/Realization/Chow/Examples/SplitResidualProbes.lean)
(`edge_reconstruction`, `reconstruct`, `residual_isLeast`,
`residual_eq_bot`, `degree_two_lt_residual`).

## Two sheets, the quadric, and the choice of operator

For $\mathbf C/\mathbf R$ use the identity and complex conjugation.
An unequal-pair evaluation identifies $rC$ with $\mathbf C$ as a real
vector space, and reversal acts by conjugation. The real lines fixed and
negated by reversal have generators $r$ and
$a=i r=\frac12 d(i)$. In split Chow the corresponding rational
generators are $O=E_{01}+E_{10}$ and $A=E_{01}-E_{10}$.
The weights are the half-sum and half-difference of the two directed
entries. Sending $uO+vA$ to $ur+va$ distinguishes all residual pairs
and intertwines reversal. The chosen ordering fixes the sign.

| Operation | Fixed generator | Alternating generator |
| --- | --- | --- |
| Intersection in rational split Chow | $O\cdot O=O$ | $A\cdot A=O$ |
| Convolution of correspondences | $O^2=1$ | $A^2=-1$ |
| Multiplication of tensors | $r^2=r$ | $a^2=-r$ |

The comparison is linear. The different squares rule out treating it as
a multiplicative identification for local intersection. See
[Flip](../GaloisResidual/GaloisResidual/Flip.lean),
[Graph](../GaloisResidual/GaloisResidual/Graph.lean) and
[QuadricResidualPairs](../../HodgeConjecture/Realization/Betti/QuadricResidualPairs.lean).
`residual_finrank`, `reversePair_neg_iff` and `normalized_test_generates`
give the rational dimension, the sign line and the reconstruction from a
single normalized reading and its self-intersection.

For $X=\mathbf P^1\times\mathbf P^1$ take $S$ to be the geometric
factor exchange on $H^2(X,\mathbf Q)$, $P=(1-S)/2$, and $t_\Delta,t_\Gamma$
the diagonal and conjugation-graph tests of [0073](0073-lagrangian-rulings.md).
The chosen comparison is
$$
F(z)=t_\Delta(z)(1-r)+t_\Gamma(z)a,\qquad rF(z)=F(Pz).
$$
The second equality is `graph_residual`. Its proof uses the two graph
identities under exchange. The sign of conjugation is essential.
`graph_pair_square` compares this residual with the rational pair tests.
The normalization $t_\Gamma(z)=1$ supplies $a$ and its square supplies
$-r$. This is a constructed comparison on the named spaces. We do not
deduce a canonical cycle-valued functor from the tensor decomposition.

Two separate arguments now apply.

1. **Exclusion.** Restrict an anti-invariant class to one first-factor chart.
   If the restriction vanishes, overlap injectivity and Mayer–Vietoris
   put the class on the line of the first fiber. Exchange and the
   diagonal test force it to be zero. The local chart generator then
   shows that the signed difference of the two fiber classes spans
   the anti-invariant part. Its graph value is $-2$. Thus
   $\operatorname{im}P\cap\ker t_\Gamma=0$.
2. **Matching.** For every reading $t_\Gamma(z)$ the class
   $-\frac12 t_\Gamma(z)(H-V)$ lies in ordinary rational Chow and
   its realization has that reading in $\operatorname{im}P$.
   The exclusion criterion identifies the realization with $Pz$.
   The supported difference of the two Thom classes gives the same
   answer after forgetting supports.

See [QuadricResidualSupport](../../HodgeConjecture/Realization/Betti/QuadricResidualSupport.lean),
[QuadricResidualProbe](../../HodgeConjecture/Realization/Betti/QuadricResidualProbe.lean)
and [Comparison](../GaloisResidual/GaloisResidual/Comparison.lean).
`graph_exclusion` and `sign_algebraic` carry out the two steps.
`direction` uses the imported equal-output equivalence to recover
the vanishing cycle from the two rulings. `vanishing_iff` connects the
tensor projector with the contraction in [0074](0074-quadric-specialization.md).
The latter comparison uses the previously established specialization
calculation. The new local proof of `sign_algebraic` avoids the global
spanning theorem for ambient $H^2$. It still uses local cohomology,
the geometric fiber classes and the existing product Chow realization.

## What is still open

The exclusion argument allows linear measurements from restrictions,
pairings or other operators. Its proof does not assume the existence of
a Lagrangian. The quadric supplies an example with an independently
identified shrinking sphere. In another toric example one would need
to specify the actual symmetry action, prove detection on each proposed
summand and exhibit algebraic witnesses matching the readings there.
Irreducibility and a nonzero reading alone supply only detection.
The result gives no general comparison between rational Hodge and
Galois-invariant étale classes, no construction of general algebraic
Künneth or Lefschetz projectors, and no proof of the Hodge or Tate conjectures.

The [manuscript](../../paper/main.tex) gives the intrinsic results in
§2.4, the split calculation and criterion in §5.2, and the quadric
application in §5.3. See the [parity table](0005-semantic-parity-cleanup.md#residual-generation-and-quadric-specialization)
for the correspondence with Lean. For the checks and revisions see the
[package record](../GaloisResidual/README.md).
