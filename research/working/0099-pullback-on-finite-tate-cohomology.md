# Pullback on finite Tate cohomology

Working note, 2026-12-30. This continues the [two lifts of one slice](0098-countability-by-field-descent.md)
after the plane comparison at `8f905bf729337a3e8a557133d259c67141f48c46`
and the manuscript at `9769d4f1582acc2aaec095bc7f6570d972ac9f5a`.

## What the projection does

Let $f:X\to Y$ be a morphism of schemes in universe zero. An étale
chart $U\to Y$ gives a cartesian square

$$
\begin{array}{ccc}
U\times_Y X&\xrightarrow{\pi_1}&U\\
{\scriptstyle \pi_2}\downarrow&&\downarrow\\
X&\xrightarrow{f}&Y.
\end{array}
$$

Write $R_Y$ for restriction of abelian sheaves from the absolute big
étale site and $L=f^{-1}$ for the small-site inverse image. Pulling
sections back along $\pi_1$ and taking the adjoint gives
$\theta_F:L R_Y F\to R_X F$. For the identity chart the first
projection, after identifying the fiber product with $X$, is $f$.
This determines the action on the sheaf representing sections.

For every abelian sheaf $F$ on the big site and every $i\geq 0$,
`EtaleCohomology.bigSmall_pull` proves that the big-to-small comparison
carries pullback of $x\in H^i(Y,F)$ to the extension obtained by applying
$L$ to its comparison, pulling back along $e:\mathbf Z_X\simeq L\mathbf Z_Y$
and pushing out along $\theta_F$. No invertibility of $\theta_F$ is needed
for this square.

## Why the coefficient comparison is invertible

Suppose $Y\to\operatorname{Spec}k$ for an algebraically closed field
of characteristic zero. No smoothness, connectedness or reducedness is
required. Take a positive integer $m$. In a local $k$-algebra $A$ let
$x^m=1$. Its residue is algebraic over $k$, hence is the image of a
$c\in k$ with $c^m=1$. The second factor in

$$
0=c^m-x^m=(c-x)\sum_{j=0}^{m-1}c^jx^{m-1-j}
$$

has residue $mc^{m-1}\ne0$, so $x=c$ in $A$. This works even with
nilpotents. On a chart the stalk equality holds on some open
neighborhood of the point. The resulting opens cover the chart, and
the root may vary between components. The empty chart admits the empty
cover. Pullback from $k$ is injective on every nonempty chart.

Sheafification therefore identifies the constant sheaf on $\mu_m(k)$
with the restricted roots sheaf. Evaluating that identification on the
identity chart proves that it commutes with $\theta$, so $\theta$ is
invertible on roots. Write $A_Y=\mu_{\ell^n,Y}$, $A_X=\mu_{\ell^n,X}$
for the small-site coefficients, for any prime $\ell$ and $n\geq0$.
Let $b:L A_Y\to A_X$ denote $\theta$ conjugated by the two
restriction isomorphisms.

For any $f$ and $i,n\geq0$, `EtaleRuling.smallPull_eq` gives exactly

$$
\mathrm{smallPull}_{\ell,i,n}(f)(x)
   = b_*\, e^*\, L(x),
\qquad x\in\operatorname{Ext}^i(\mathbf Z_Y,A_Y).
$$

`EtaleRuling.muPull_isIso` supplies invertibility of $b$ with the field
hypotheses above. These statements concern the original map, including
its change of coefficients at both endpoints.

## Exactly what remains for countability

Take $k=\overline{\mathbf Q}\subset\mathbf C$, $T_F=\mathbf A^4_F$,
$p:T_{\mathbf C}\to T_k$ and $W=\mathbf A^3_{\mathbf C}$. Let $D p^*$
be the functor `exactPlus (inverseImage p)` on the bounded-below derived
categories and put $Z_i=\mathbf Z_{T_k}[-i]$. In every degree, surjectivity of

$$
\operatorname{Hom}_{D^+(T_k)}(Z_i,A_{T_k}[0])
\longrightarrow
\operatorname{Hom}_{D^+(T_{\mathbf C})}(D p^* Z_i,D p^*(A_{T_k}[0])),
\qquad x\longmapsto D p^*(x)
$$

implies surjectivity of `fieldPull ℓ i n`. The proof uses the shift
isomorphism and `Ext.mapExactFunctor_hom`, then `smallPull_eq`.
In particular, `space_countable_of_exactPlus` needs **only surjectivity
of this map for $i=2$, $n=1$**. By the two lifts, the group on $W$
is then zero. This is stronger than the countability needed by
`planeComparison_injective_of_countable`.

For the alternate presentation in `space_countable_of_derived_invariance`,
let $L'\simeq D p^*$ and $u:\mathbf Z_{T_{\mathbf C}}[-2]\simeq L'Z_2$.
Bijectivity of $x\mapsto L'(x)\circ u$ suffices. Naturality of the
functor isomorphism and cancellation of $u$ give the surjectivity above.
No choice of $u$ needs to agree with the one used to identify sections.
The earlier theorem `smallPull_surjective_of_derived`, with a square
supplied as input, is independent of this proof.

## Upstream comparison

The [optional Lean check](../optional/FieldInvariance.lean) uses the
[Galois pin of Axiom/Stacks](https://github.com/AxiomMath/Stacks/tree/f56a316ddf7a930906d88b78d6f9a2668cffd0cf).
In a separate environment we compiled the missing dependencies for
`BaseChangeContinuous` and `BaseChangeBoundedBelow`. On that pin the
base-change functor gives the same sheaf inverse image by reflexivity.
`rightDerivedFunctorPlusIsoMapDerivedCategoryPlus` identifies the total
right derived functor with `exactPlus`. This is where exactness matters.

`HodgeConjecture.Research.FieldInvariance.countable_of_invariance`
specializes the upstream statement with its source isomorphism as a
parameter. It supplies the two separably closed fields, the affine
structure maps, quasi-compactness and quasi-separatedness, the cartesian
square and `rootsHomology_local` for every homology sheaf. The pinned
declaration writes the source as `singleFunctor _ (-q)`, hence its
argument is $q=-2$ to place the source in degree two. The ordinary
cohomology group under study is $H^2$.

The outstanding dependency is
[`bijective_etaleCohomology_pullback_of_isSepClosed`](https://github.com/AxiomMath/Stacks/blob/f56a316ddf7a930906d88b78d6f9a2668cffd0cf/StacksFrontier/AlgebraicGeometry/EtaleCohomology/SmoothBaseChange/SeparablyClosedFieldInvariance.lean#L72-L85)
with `singleConstantZPullbackIso`. The full import closure had over
13,000 uncached Stacks modules at the initial scan. The optional check
does not import the theorem or certify its proof dependencies.
[Stacks Project, Lemma 59.90.2(1)](https://stacks.math.columbia.edu/tag/0F0B)
supplies the mathematical statement on paper.

## Verification

Run `make LAKE='lake --no-cache' check-plane-injection` from the Hodge
repository. [The audit](../PlaneInjectionVerification.lean) checks the
formula on Ext, the local proof of constancy and the route to countability.
It excludes the older assumed square, the singular calculation, the four
line and surface bounds and the conclusion about the plane from this last
route.

The optional comparison uses Lean 4.35.0, Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679` and Axiom/Stacks
`f56a316ddf7a930906d88b78d6f9a2668cffd0cf`. With `STACKS` pointing to
that checkout, build the following two targets there and run the final
command in the Hodge repository.

```sh
(
  cd "$STACKS" &&
  lake --no-cache build \
    StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow \
    StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeContinuous
)
LEAN_PATH="$(lake --no-cache env printenv LEAN_PATH):$STACKS/.lake/build/lib/lean" \
  lean research/optional/FieldInvariance.lean
```

The local check used a temporary build directory layered over the pinned
cache. The normal Hodge build does not require this path.

On 2026-12-30, the main audit passed 373 layer checks, a 4,312-job
build, 25 examples, 129 named declaration checks and 13 dependency
checks. The permitted axioms were `propext`, `Classical.choice` and
`Quot.sound`. The conditional `countable_of_invariance` theorem was
checked separately with the same axiom set. The [full Linux audit](../optional/README.md)
that imports the upstream field-invariance proof remains pending.
