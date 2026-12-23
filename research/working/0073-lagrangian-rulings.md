# What does a Lagrangian detect on the product of two lines?

Local working calculation, 2026-12-23. The starting question is whether
Lagrangian tori from an integrable system can pick out algebraic cycles.
Here the regular tori miss every degree-two class. A different Lagrangian
on the same surface detects the entire primitive line.

## Two tests on the same surface

Take $X=\mathbf P^1_{\mathbf C}\times\mathbf P^1_{\mathbf C}$ with the
same normalized Fubini–Study form $\sigma$ on both factors. Write
$H=\mathbf P^1\times\{0\}$, $V=\{0\}\times\mathbf P^1$ and $F=H\cup V$.
Let $h_i$ be the pullback of the positive point class by projection $i$.
The order matters. We have $\operatorname{cl}(H)=h_2$ and
$\operatorname{cl}(V)=h_1$.

1. Each regular moment fiber is a product of circles $(ru,sv)$ in the
   affine coordinates, with $r,s>0$ and $|u|=|v|=1$. It lies in
   $X\setminus F\simeq\mathbf C^2$. Every ambient class in rational $H^2$
   restricts to zero. The torus also bounds the product of a disk and a circle.
2. The graph $\Gamma$ of $c(z)=\bar z$, oriented via its first projection,
   is a sphere. Since $c^*\sigma=-\sigma$, the pullback of the product
   symplectic form is $\sigma+c^*\sigma=0$. Hence $\Gamma$ is Lagrangian.
   Its projection degrees are $1,-1$. On every $z=ah_1+bh_2$ the
   restriction coordinate is $a-b$, exactly the evaluation on $H-V$.

Denote the restriction coordinates on the diagonal and on $\Gamma$ by
$t_\Delta,t_\Gamma$. They are $a+b$ and $a-b$. For the equal-area
polarization $\omega=h_1+h_2$, the usual product cohomology ring gives
$z\omega=(a+b)h_1h_2$. Thus the primitive line is the diagonal kernel.
On that line the algebraic answer, with its coefficient, is

$$
z=\operatorname{cl}\left(-\frac{t_\Gamma(z)}{2}\,(H-V)\right).
$$

The minus sign is forced by $t_\Gamma(h_2-h_1)=-2$. The real sphere
and the signed algebraic cycle have different supports. The equality
concerns their degree-two evaluations.

## What is checked in Lean

The local proof commit is `0a8b09b511812becd5cba508bcf39177337d9bdd`, based on `e54b16787ef00712448f4137b83c90993a427730`.
The [focused checks](../ProjectiveLineProductChowRealizationVerification.lean)
give the exact declaration inventory. The modules use the existing
[ordinary Chow realization](0058-chow-class-witness.md) of this product.
Import `HodgeConjecture.Realization.Betti.ProjectiveLineProductConjugateGraph`
directly. This exploratory calculation is separate from the main proof imports.

- [ProjectiveLineProductGraph](../../HodgeConjecture/Realization/Betti/ProjectiveLineProductGraph.lean).
  For every continuous endomorphism $f$ of the complex projective line,
  `test_eq` computes the graph test as $a+d b$, where $d$ is computed by
  pullback in singular $H^2$. `rulingTest_iff` says an ordinary rational
  Chow class gives this functional for every $z$ exactly when it equals
  $H+dV$. Evaluation on a divisor uses its two Chow coefficients and
  the actual two ruling restrictions.
- [ProjectiveLineConjugation](../../HodgeConjecture/Realization/Betti/ProjectiveLineConjugation.lean).
  `cohomologyPullback_conj` proves the sign on every $H^2$ class by
  inversion on the unit circle and Mayer–Vietoris naturality.
- [ProjectiveLineProductRulingSupport](../../HodgeConjecture/Realization/Betti/ProjectiveLineProductRulingSupport.lean).
  `forget_bijective` proves that $H^2_F(X)\to H^2(X)$ is an isomorphism
  using vanishing of $H^1$ and $H^2$ on the contractible complement.
  `firstLift` and `secondLift` extend the actual fiber Thom classes
  to the union. The two fibers intersect, so clopen splitting does not apply.
- [ProjectiveLineProductConjugateGraph](../../HodgeConjecture/Realization/Betti/ProjectiveLineProductConjugateGraph.lean)
  continues the `ProjectiveLineProductGraph` namespace.
  `circleProduct_pullback_zero` proves vanishing for all nonzero complex
  scales. `graph_tests_injective` proves joint detection.
  `test_conj_iff`, `signed_test` and `diagonal_kernel_iff` prove the
  signed Chow calculation above. For $t_\Delta(z)=0$,
  `diagonal_kernel_lift` says a relative class forgets to $z$ exactly
  when it equals $-\tfrac12t_\Gamma(z)(\tau_H-\tau_V)$,
  where $\tau_H$ is `secondLift` and $\tau_V$ is `firstLift`.
  This is an explicit
  instance of the support question in [0072](0072-ambient-realization.md)
  using the product-specific realization.

## Geometric scope and a limit on the torus idea

The differential-form argument, the cup-product interpretation of
primitivity and the following intersection calculation are on paper.
Lean computes the pullbacks, Chow representatives and relative lifts.
No Floer or mirror equivalence enters these results.

In fact, every embedded Lagrangian torus in this surface has zero
homology class. For a closed connected oriented embedded Lagrangian
surface $L$ of genus $g$, zero area gives $[L]=q(H-V)$ with $q\in\mathbf Z$.
The self-intersection is $-2q^2$. A compatible complex structure identifies
the tangent and normal bundles with reversed orientation, since ordering
the frame as $(v_1,v_2,Jv_1,Jv_2)$ swaps two entries of the complex frame.
Hence $[L]^2=-\chi(L)=2g-2$, giving $q^2=1-g$.
A torus gives $q=0$ and a sphere gives $q=\pm1$. For the broader
uniruled case see [Dai, Ho and Li, introduction](https://msp.org/agt/2019/19-6/agt-v19-n6-p05-p.pdf#page=1).

The product already has a full algebraic basis. The open question is how
to produce suitable algebraic supports before such a basis is known.
A concrete next test is $(\mathbf P^1)^4$ with equal areas. Compare the
three pairings into products of conjugation graphs against the primitive
degree-four subspace, keeping the signs and the algebraic supports explicit.

## Reproduction

Run `LEAN_NUM_THREADS=1 make check-projective-line-product-chow-realization`
from the repository root. The focused run passed 201 layer checks, a 4,250-job
build, three signed examples and 109 declaration checks, including 56 new
names. The enforced axiom allowlist is `propext`, `Classical.choice` and
`Quot.sound`.
