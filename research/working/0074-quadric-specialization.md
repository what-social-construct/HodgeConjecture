# Which part of a quadric surface vanishes?

Local working calculation, 2026-12-23. This follows
[the two graph tests on the product of lines](0073-lagrangian-rulings.md).
The graph that detected the signed ruling class there is a vanishing
sphere for an explicit degeneration. Its class generates the entire
kernel of specialization on rational singular $H_2$.

## The theorem

Let $Q_t$ be the projective quadric $x^2+y^2+z^2=tw^2$ over $\mathbf C$.
Use the base fiber $Q_1$, identified below with
$X=\mathbf P^1(\mathbf C)\times\mathbf P^1(\mathbf C)$. Use rational
coefficients throughout. Write $H$ for the horizontal line and $V$ for
the vertical line, with the line generator normalized by the affine-cover
generator of $H^2(\mathbf P^1)$. Write $h_1=\operatorname{cl}(V)$ and
$h_2=\operatorname{cl}(H)$. Distinguish the two classes

$$
\gamma=[\Gamma_{\mathrm{conj}}]=[H]-[V]\in H_2(X),\qquad
\delta=\operatorname{cl}(H-V)=h_2-h_1\in H^2(X).
$$

Here $\Gamma_{\mathrm{conj}}$ is the graph of complex conjugation,
parametrized by its first projection. The equivalence $R$ called
`rulings` sends $h_1$ to $[V]$ and $h_2$ to $[H]$. It is constructed
using the two coordinate sections and evaluation on singular homology.
For $z=ah_1+bh_2$, restriction to the diagonal gives
$t_\Delta(z)=a+b$, while $t_\Gamma(z)=\langle z,\gamma\rangle=a-b$.
In particular $\langle\delta,\gamma\rangle=-2$.

Let $q:X\to Q_0$ be the contraction below, $\mathrm{sp}=q_*$ on
$H_2$, and $T$ the return map on $H_2$ for one positive turn around
zero. The following identities hold for every $x\in H_2(X)$ and
$z\in H^2(X)$.

$$
\begin{aligned}
T x &= x+\langle\delta,x\rangle\gamma,
& T^*z &= z+t_\Gamma(z)\delta,\\
\mathrm{sp}(Rz)&=t_\Delta(z)\,\mathrm{sp}([V]),
&\mathrm{sp}([V])&=\mathrm{sp}([H])\ne0,\\
\ker\mathrm{sp}&=\mathbf Q\gamma
=\operatorname{im}(1-T)=\operatorname{im}\tfrac{1-T}{2},
&\operatorname{im}q^*&=\ker t_\Gamma=\ker(1-T^*).
\end{aligned}
$$

In particular the graph **detects** the class which specialization **kills**.
For any $x$, its component in the vanishing line is
$-\frac12\langle\delta,x\rangle\gamma$. For $z$ with $\mathrm{sp}(Rz)=0$,
the unique ordinary rational Chow class on $X$ realizing $z$ is
$-\frac12 t_\Gamma(z)(H-V)$. On the union $F$ of the two zero-coordinate
rulings, the unique class in $H^2_F(X)$ forgetting to $z$ is
$-\frac12 t_\Gamma(z)(\tau_H-\tau_V)$, using the two extended Thom
classes. This uniqueness concerns the specified support $F$.

The main declarations are in
[QuadricSpecialization](../../HodgeConjecture/Realization/Betti/QuadricSpecialization.lean)
(`cone_image`, `cone_invariant`, `specialize_formula`, `sp_vertical_ne_zero`,
`sp_kernel`, `homology_reflection`, `sp_sign`, `sp_variation`) and
[QuadricVanishingCycle](../../HodgeConjecture/Realization/Betti/QuadricVanishingCycle.lean)
(`geometric_difference`, `geometric_kernel`, `recover`, `chow_iff`,
`chow_unique`, `supported_unique`, `graph_detects`).
Import `HodgeConjecture.Realization.Betti.QuadricVanishingCycle` for the
whole calculation.

## Two families with a common base chart

Set $t=s^2$. For $s\ne0$, the determinant of

$$
B_s(v)=\begin{pmatrix}sw+z&x-iy\\x+iy&sw-z\end{pmatrix}
$$

vanishes precisely on $Q_{s^2}$. Inverting $B_s$ on projective rank-one
matrices gives the Segre chart $C_s$ used for transport. Projective
points in Lean are Hermitian projections on $\mathbf C^4$ with the
pointwise topology. `QuadricProjectiveSpace.proj_eq_iff` identifies two
nonzero representatives precisely up to a nonzero complex scalar.
`SegreContinuous.descend` proves continuity using local representatives.

* **Lines.** For every $s$, `QuadricRulings.lines_through_P` classifies
  the two-dimensional complex vector subspaces through
  $P=[0:i:1:0]$ contained in the affine cone. The possibilities are
  $L_s$ and $L_{-s}$, where $L_s$ has equations $x=sw$, $y=iz$.
  They coincide exactly at $s=0$. For $s\ne0$ they have second coordinate
  $1$ and first coordinate $-1$, respectively, in the chart $C_s$.
  `QuadricLines.mem_line_iff_range` and `mem_line_neg_iff_range` identify
  the two parametrizations, and `push_horizontalMap` and `push_verticalMap`
  compute their singular classes.
* **Loop.** For any continuous $f$ on $[0,1]$ satisfying
  $f(u)^2=\exp(2\pi i u)$ we have $f(1)=-f(0)$. Changing roots gives
  $C_{-s}(p,q)=C_s(Jq,Jp)$, where $J(z)=-1/z$ interchanges zero and
  infinity. `QuadricTransport.continuous_chart`, `chart_endpoint`,
  `continuous_loopChart` and `loopChart_endpoint` verify the continuous
  transport and its return. `QuadricMonodromy.monodromy_eq_swap` identifies
  its pullback on $H^2$ with pullback along the actual scheme factor swap.
  The two $J$ factors act trivially on $H^2(\mathbf P^1)$.
* **Contraction.** For a Segre matrix $M=pq^{\mathsf T}$ and the
  Hermitian projector $P_p$ onto the first line, form
  $N=M+(s-1)\operatorname{tr}(M)P_p$. Use $B_s(v)=N$ with
  $w=\operatorname{tr}(M)/2$. This formula extends across $s=0$.
  `QuadricFamily.matrix_deform` and `QuadricSmoothing.continuous_family`
  give a jointly continuous projective family $D_s$.
  `smoothHomeomorph` identifies each nonzero fiber. The second Segre
  coordinate can change in this family. `QuadricVanishingCycle.common_chart`
  proves $D_1=C_1$ and `return_chart` identifies the loop endpoint there.
  `QuadricSmoothing.family_zero` identifies $D_0$ with $q$.
* **Sphere.** For real $s$, `QuadricSmoothing.family_graph` maps
  $(p,\bar p)$ to $[s\,u(p):1]$ with $u(p)\in S^2$. For $s\ne0$,
  `QuadricVanishingSphere.sphereHomeomorph` parametrizes the whole real
  sphere of radius $|s|$ and `QuadricDescent.patch_represents` relates
  it to $C_s$. At zero it contracts to $[0:0:0:1]$.
  `QuadricCone.coneMap_fibers` and `coneHomeomorph` show that the
  quotient collapsing precisely this graph is homeomorphic to $Q_0$.

For the pencil and the exchange of rulings see
[Jahnke and Radloff, Example 2.2](https://arxiv.org/pdf/math/0601769#page=4)
with $t$ replaced by $-t$. For the surface sign compare
[Dolgachev, equations (8.4) and (8.5)](https://sites.lsa.umich.edu/idolga/wp-content/uploads/sites/1334/2024/08/reflections08.pdf#page=43).
Lean proves the formulas in this example directly.

## Why the kernel has no other classes

The reverse inclusion is the step that needs topology. Restricting
$q^*w$ to the graph gives zero because the composite is constant.
Conversely, `QuadricGraphNeighborhood.exists_neighborhood` uses a
normalized straight-line homotopy in sphere coordinates. If the graph
test of $z$ vanishes then $z$ restricts to zero on an open neighborhood
of the graph. The general lemma
[PinchDescent.descends](../../HodgeConjecture/Realization/Betti/PinchDescent.lean)
applies in any degree to a closed subset of a space and an open
neighborhood on which the class vanishes. Excision on the complementary
closed support descends the class to the quotient. This proves the
pullback image equality without assuming a specialization sequence.

[SingularHomologyEvaluation](../../HodgeConjecture/Realization/Betti/SingularHomologyEvaluation.lean)
identifies rational singular cohomology with the full linear dual of
singular homology and proves naturality. Only the construction of a
representative for an arbitrary functional on cohomology uses finite
dimensionality. The cone needs no finiteness hypothesis.
`QuadricRulingHomology.vanishingCycle_eq` follows by evaluating the graph
and the two coordinate sections. The descending class $h_1+h_2$ pairs
to one with $[V]$, so $\mathrm{sp}([V])\ne0$.
Since $\gamma$ dies, the formula for $\mathrm{sp}(Rz)$ follows.
This argument computes the image of $q^*$ and the kernel of $q_*$.
It leaves surjectivity onto all of $H_2(Q_0)$ unasserted.

## What the comparison with Galois gives

We use the comparison square from *Galois Obstruction Theory*, section 4,
`eq:projector-comparison`, at [published revision `70f1621`](https://github.com/what-social-construct/galois-obstruction-theory/tree/70f1621df8f5f4e40dd891aaa5901a232b53ca24/manuscript/04-realization-comparisons).
The proofs in this note build without the other checkout. The later
[0075](0075-residual-probes.md) imports the decomposition directly in
a separate package.
[InvolutionSplitting.comparison_iff](../../HodgeConjecture/LinearAlgebra/InvolutionSplitting.lean)
proves for any rational vector spaces, idempotents $P,P'$ and linear map
$L$ that
$$
 LP=P'L\quad\Longleftrightarrow\quad (1-P')LP=0
 \quad\text{and}\quad P'L(1-P)=0.
$$
For an involution $S$, the complementary projectors are
$P_\pm=(1\pm S)/2$. The following three calculations keep track of
which operation and which vector space are involved.

1. **Rulings.** On ordinary $\mathrm{CH}_1(X)_{\mathbf Q}$, exchange the
   two basis classes in the proved presentation of the Chow quotient.
   `QuadricReflection.chow_square` and `mixed_zero` verify the comparison
   with $S=T^*$ on Betti classes. `sign_forget` compares supported and
   ordinary classes. On the Betti side the exchange comes from the
   scheme swap. The Chow construction uses the basis, with no general
   functorial pullback of Chow cycles required.
2. **Ordered pairs.** The transposition graph $O$ is a split Chow
   correspondence on two labels. Convolution gives $O^2=1$ and
   $(1-O)/2$ is idempotent. Intersection gives $O\cdot O=O$ and
   $\Delta\cdot O=0$. On the split $H^0$, `QuadricCollision.sheetClasses`
   sends the two weights to their linear combination of $h_1,h_2$.
   `off_square_commutes` and `convolution_comparison` identify the
   transposition and its sign projector. Separately, let $D$ act by
   intersection with the diagonal. In the order false, true, with the
   target indexing rows, the chosen linear injection is
   $$
     L(z)=\begin{pmatrix}t_\Delta(z)&-t_\Gamma(z)\\
                          t_\Gamma(z)&t_\Delta(z)\end{pmatrix}.
   $$
   [QuadricComparison](../../HodgeConjecture/Realization/Betti/QuadricComparison.lean)
   proves $DL=LP_+$, both mixed terms zero and
   $\operatorname{im}L\cap\ker D=\mathbf Q L(\delta)$
   (`intertwines`, `mixed_zero`, `residual_line`).
   Thus $\mathrm{sp}(Rz)=0$ iff $DL(z)=0$. The transposition itself
   lies outside $\operatorname{im}L$ (`off_not_in_range`). Vanishing
   here singles out the alternating line inside the two residual
   coordinates. The signs in $L$ come from orienting the unequal pairs.
3. **Square cover.** For $a\in\mathbf C$, `QuadricSquareFiber.comparison`
   sends $h_1,h_2$ to the supported point Gysin classes at
   $-\sqrt a,+\sqrt a$ for the square map on the projective line.
   `comparison_swap` intertwines exchange with deck pullback.
   `comparisonEquiv` is an equivalence when $a\ne0$. At zero the
   signed difference vanishes, and the sum is twice the point
   generator (`comparison_zero_total`). `QuadricSpecialization.square_comparison`
   proves equality of the two vanishing criteria for **every** $z$.
   This compares kernels after choosing labels. It does not identify
   the target homology of the cone with the supported cohomology of the
   square fiber.

## Scope and reproduction

This calculation uses the existing algebraic basis of the product.
The Lagrangian interpretation for equal areas is discussed in
[0073](0073-lagrangian-rulings.md). The Lean argument uses the topology
of the graph, scheme maps, singular (co)homology, the product Chow
quotient and supported Gysin classes. It proves neither a Floer or
mirror correspondence nor a general theorem about nearby cycles or
Chow specialization. The general Hodge problem still requires an
algebraic support for the detected class. A useful next test on a
different family is to produce algebraic representatives for the
vanishing part **before** an algebraic basis of the whole fiber is known.

* The original graph calculation is at
  `0a8b09b511812becd5cba508bcf39177337d9bdd`, recorded at
  `4470c4fe3dcbfbfbcd69c4a6097e8996e5966421`.
* The 24 Lean modules are at `b096c5f17980cd54d4eca9d306779cd40a0afec7`.
  The focused build and [declaration inventory](../QuadricSpecializationVerification.lean)
  are at `7c129411fc0e7ad9bcec38669ec7ebdade392f6c`.
* From the repository root run
  `LEAN_NUM_THREADS=1 make check-quadric-specialization`.
  Lean 4.35.0 passed 204 layer checks, the 4,355-job build, five regression
  examples and all 434 named declaration audits. The axiom allowlist is
  `propext`, `Classical.choice` and `Quot.sound`.
  The focused target is separate from the main Hodge proof imports.
