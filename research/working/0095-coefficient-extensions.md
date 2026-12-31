# Coefficient extensions of the signed ruling

Working note, 2026-12-30. The [Kummer sign](0093-kummer-sign.md) and
[common transition](0094-transition-chern.md) were checked at
`a97dfa1048da1275a05a3bec2587ad342072e7aa`. The corresponding §5.5
and parity table are at `067a7ae011729dcb4529887e7d683a220806c675`.

## The question

Can a field extension or a fixed-point condition eliminate a possible
extra class in the diagonal kernel? For the split quadric, each test below
detects every possible failure of the original first-chart criterion.
Even when we combine conjugation with ruling exchange, both exchange
signs contribute to the test.

Fix a prime $\ell$, including $2$. Write $K=\mathbf Q_\ell$,
$L=\mathbf P^1_{\mathbf C}$, $X=L\times_{\mathbf C}L$ and

$$
 E(Y)=K\otimes_{\mathbf Z_\ell}
 \varprojlim_n H^2(Y_{\mathrm{ét}},\mu_{\ell^n}).
$$

Let $u$ be the rational Kummer class of the transition $t$ on $L$.
The signed ruling is $v=p_2^*u-p_1^*u\ne 0$, the value of
`QuadricEtale.aVanishingCycle` at $u$. Write $d$ for the diagonal,
$j_{ab}$ for the four product charts and $j=j_{00}$. For any field
extension $N/K$ write $d_N^*$ and $j_{ab,N}^*$ for the scalar
extensions of these pullbacks. Put

$$
 D_N=\ker d_N^*,\qquad
 J_N=D_N\cap\bigcap_{a,b}\ker j_{ab,N}^*
 \quad\subset N\otimes_K E(X).
$$

Identify $K\otimes_K E(X)$ with $E(X)$. The open condition
`EtaleRuling.RationalCorner ℓ` says $j^*z=0$ for all $z\in D_K$.
All schemes here stay over $\mathbf C$. The field actions below
are on coefficients. An arithmetic Galois action arising from a
model of $X$ over a smaller field would be additional data.

## One transition, two scalar extensions

Let $\mathcal P$ be the additive group of Laurent transitions modulo
changes of trivializations on the ordered cover of $L$. For any field
$F$ the map $F\otimes_{\mathbf Z}\mathcal P\to F$ sending
$a\otimes[t^m]$ to $am$ is a linear equivalence. The two realizations
use this same integral coordinate.

* Over $\mathbf C$, $a\otimes x\mapsto a\,c_{\rm dR}(x)$ is a linear
  equivalence onto scheme de Rham $H^2(L/\mathbf C)$.
* Over $K$, $a\otimes x\mapsto a\otimes_{\mathbf Z_\ell} c_\ell(x)$
  is injective with image $Ku\subset E(L)$.

The construction requires no field map between $\mathbf C$ and $K$.
The [scalar maps](../../HodgeConjecture/Realization/ProjectiveLineTransitionScalars.lean)
are `ProjectiveLineTransition.coeff`, `schemeExtension` and
`etaleExtension`. The corresponding `_tmul` lemmas, `etaleExtension_injective`
and `etaleExtension_range` give the formulas and the precise image.

## The signed image after extension

For every $N/K$ the [signed map](../../HodgeConjecture/Realization/ProjectiveLineSignedExtension.lean)
is the injection

$$
 T_N:N\otimes_{\mathbf Z}\mathcal P\longrightarrow N\otimes_K E(X),
 \qquad a\otimes[t^m]\longmapsto (am)\otimes v .
$$

`ProjectiveLineTransition.signedExtension_tmul` identifies this with the
rational Kummer realization followed by the difference of pullbacks.
`signedExtension_iff` gives a unique preimage exactly for classes in
$J_N$. The two image statements are

$$
 \operatorname{im} T_N=J_N=N(1\otimes v),\qquad
 \operatorname{im} T_N=D_N\ \Longleftrightarrow
 \text{RationalCorner}(\ell).
$$

In [ChartBaseChange](../../HodgeConjecture/Realization/Etale/ChartBaseChange.lean),
`EtaleRuling.rational_signed_baseChange` applies
`Module.Flat.ker_lTensor_eq` to the product of the five restrictions,
using the [original joint kernel](0092-kummer-charts.md).
`kernel_baseChange_iff_rationalCorner` uses `Submodule.baseChange_inj`
to reflect equality. This gives `ProjectiveLineTransition.signedExtension_full_iff`
without a dimension assumption on either ambient space.

## Descent and the two signs

For finite Galois $N/K$, the classes in $J_N$ fixed by every coefficient
automorphism are exactly $1\otimes(cv)$ with unique $c\in K$.
[CoefficientDescent](../../HodgeConjecture/Realization/Etale/CoefficientDescent.lean)
proves `EtaleRuling.fixed_signed_iff` using
`GaloisDescent.mem_range_tensorInclude_iff_fixed`, the
[adapter from Galois Obstruction Theory](0061-galois-harmonic-coverage.md).
For any $N/K$, if $g\in\operatorname{Aut}_K(N)$ negates some nonzero
$a\in N$, then `rationalCorner_iff_anti_test` allows the chart test
to be restricted to $x\in D_N$ with $gx=-x$. A counterexample $z$
downstairs would give the counterexample $a\otimes z$ upstairs.

Take $N=K(\omega)$ with $\omega^2=\ell$ and $\sigma(\omega)=-\omega$.
[PadicQuadratic](../../HodgeConjecture/LinearAlgebra/PadicQuadratic.lean)
proves `no_square` by valuation parity, checks the field and finite
Galois instances, and proves `finrank_eq_two`, `omega_sq` and
`conjugation_omega`. Write $s$ for exchange on $E(X)$ extended to $N$,
and $\sigma$ for conjugation on the coefficient factor. For
$q=T_N(\omega\otimes[t])=\omega\otimes v$ we have

$$
 q\ne0,\qquad sq=-q,\qquad \sigma q=-q,\qquad \sigma s q=q,
 \qquad q\notin 1\otimes E(X).
$$

These are `ProjectiveLineTransition.quadraticCycle_ne_zero`,
`quadraticCycle_signs` and `quadraticCycle_fixed_not_descended`.
The line $N(1\otimes v)$ is defined over $K$. Its generator $q$ is
fixed by the combined action and fails ordinary coefficient descent.

## Which fixed locus detects the residual?

[QuadraticSign](../../HodgeConjecture/Realization/Etale/QuadraticSign.lean)
proves `EtaleRuling.anti_tensor_iff` for every $K$-vector space $V$.
If $\sigma x=-x$ in $N\otimes_K V$, then $x=\omega\otimes y$ for a
unique $y\in V$. Indeed the coefficient of $1$ in the expansion in
$1,\omega$ must vanish since $2\ne 0$ in $K$. On $J_N$, exchange is
minus the identity, so `anti_signed_iff` and `twisted_signed_iff` give

$$
 \{x\in J_N:\sigma x=-x\}=\{x\in J_N:\sigma s x=x\}=Kq .
$$

For the **full** diagonal kernel the following are equivalent.

1. `RationalCorner ℓ` holds.
2. Every $x\in D_N$ with $\sigma x=-x$ restricts to zero under $j_N^*$.
3. $\{x\in D_N:\sigma x=-x\}=Kq$.
4. Every $x\in D_N$ with $\sigma s x=x$ restricts to zero under $j_N^*$.
5. $\{x\in D_N:\sigma s x=x\}=Kq$.

The declarations are `rationalCorner_iff_quadratic_test`,
`rationalCorner_iff_anti_line`, `rationalCorner_iff_twisted_test` and
`rationalCorner_iff_twisted_line`. For the last two, take $z\in D_K$.
The identities $s^2=1$ and $d^*s=d^*$ put both tensors

$$
 1\otimes(z+sz),\qquad \omega\otimes(z-sz)
$$

in $D_N$ and both are fixed by $\sigma s$. If their first-chart
restrictions vanish, so do $j^*(z+sz)$ and $j^*(z-sz)$. Adding gives
$2j^*z=0$, hence $j^*z=0$. Conversely `chart_zero_baseChange` uses
`rationalCorner_iff_all` to obtain all four chart vanishings after
scalar extension. The calculation at $\ell=2$ uses rational coefficients.

**Remaining input.** To obtain the full line it suffices to prove (4).
The field extension separates the two symmetry types. Vanishing on
this larger fixed locus remains open in Lean. A general Hodge realization
and an étale specialization map to the cone lie outside this result.

## Verification

The Lean declarations and regression checks are at
`8f905bf729337a3e8a557133d259c67141f48c46`.

From the repository root run
`LEAN_NUM_THREADS=1 make LAKE='lake --no-cache' check-projective-line-transition`.
The [audit](../ProjectiveLineTransitionVerification.lean) lists the
declarations in the six new modules alongside the integral comparison.

On 2026-12-30 the focused Lean 4.35.0 target passed 342 layer checks,
a 4,581-job build, 22 verification examples, 86 named declaration checks
(46 new) and 14 proof-dependency checks. The only permitted axioms were
`propext`, `Classical.choice` and `Quot.sound`. The dependency checks
exclude `EtaleLine.LineBound`, `QuadricEtale.QuadricBound`,
`QuadricEtale.PrimeQuadricBound` and `QuadricEtale.SmallQuadricBound`
from every endpoint. The five integral comparison checks also exclude
`EtaleRuling.kummerChart` and `EtaleRuling.lineKernel_card`. The joint
kernel calculation uses the earlier chart results.
