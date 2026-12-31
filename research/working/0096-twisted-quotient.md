# The combined fixed locus and its Kummer obstruction

Working note, 2026-12-30. This continues the
[coefficient extension calculation](0095-coefficient-extensions.md).
The last pushed Lean and manuscript checkpoints were
`a97dfa1048da1275a05a3bec2587ad342072e7aa` and
`067a7ae011729dcb4529887e7d683a220806c675`. The field extension and
the calculation here follow those checkpoints.

## The residual quotient

Fix a prime $\ell$, allowing $\ell=2$. Let $K=\mathbf Q_\ell$,
$N=K(\omega)$ with $\omega^2=\ell$, $L=\mathbf P^1_{\mathbf C}$ and
$X=L\times_{\mathbf C}L$. Let $d:L\to X$ be the diagonal, $s$ exchange
of the rulings, $j_{ij}$ the four affine product charts, and $\sigma$
coefficient conjugation on $N$ over $K$. All schemes stay over $\mathbf C$.

Write

$$
 I(Y)=\varprojlim_n H^2(Y_{\mathrm{ét}},\mu_{\ell^n}),\qquad
 E(Y)=K\otimes_{\mathbf Z_\ell} I(Y),\qquad
 B(Y)=H^2(Y_{\mathrm{ét}},\mathbf G_m).
$$

Use $T_\ell B=\varprojlim_n B[\ell^n]$ with transition multiplication by
$\ell$ and $V_\ell B=K\otimes_{\mathbf Z_\ell}T_\ell B$. The input
$B$ is the whole degree-two group. Every term of a compatible sequence
lies in its torsion subgroup.

Let $D=\ker(d^*:E(X)\to E(L))$ and
$F=\{x\in N\otimes_K D:\sigma s x=x\}$. As before $v=p_2^*u-p_1^*u$
for the normalized Kummer class $u$ of the Laurent transition and
$q=\omega\otimes v$. Then **without a cohomology size bound** there is
a $K$-linear equivalence

$$
 \boxed{\displaystyle
 F/Kq \ \simeq\ \ker\!\left(V_\ell B(X)\xrightarrow{d^*} V_\ell B(L)\right).}
$$

The isomorphism uses the specified generator $\omega$. Its existence
and formula are checked in Lean. The vanishing of this quotient is the
remaining geometric question in Lean.

### The two arrows

1. [TwistedDiagonal](../../HodgeConjecture/Realization/Etale/TwistedDiagonal.lean)
   constructs `EtaleRuling.twistedDiagonalEquiv` from $D$ to $F$ by
   $z\mapsto 1\otimes(z+sz)/2+\omega\otimes(z-sz)/2$.
   Each class $1\otimes a+\omega\otimes b$ in $F$ has $sa=a$ and
   $sb=-b$. The inverse adds $a+b$. The lemmas
   `twistedDiagonalEquiv_apply`, `twistedDiagonalEquiv_symm_apply` and
   `twistedDiagonalEquiv_normalized` check these formulas and $v\mapsto q$.
   This is a change of coordinates over $K$. Ordinary coefficient
   descent would require $\sigma x=x$.
2. [TwistedQuotient](../../HodgeConjecture/Realization/Etale/TwistedQuotient.lean)
   sends $1\otimes a+\omega\otimes b$ to the rational Kummer obstruction
   of $a+b$. The map is `twistedObstruction`. Its value, surjectivity
   and kernel are `twistedObstruction_apply`, `twistedObstruction_surjective`
   and `ker_twistedObstruction`. The first isomorphism theorem gives
   `twistedQuotientEquiv` with `twistedQuotientEquiv_mk` on representatives.
   The audit checks that `twistedGenerator` has underlying vector
   `ProjectiveLineTransition.quadraticCycle` from note 0095.

## Why every compatible obstruction lifts

For any complex scheme in the project's universe, the obstruction
$b_n:H^2(Y_{\mathrm{ét}},\mu_{\ell^n})\to B(Y)$ has image $B(Y)[\ell^n]$.
Write $r_n$ for the coefficient transition. The Kummer square gives
$b_n r_n=\ell b_{n+1}$. Given $z_0=0$ and $\ell z_{n+1}=z_n$, suppose
$x_n$ lifts $z_n$. Choose any lift $y$ of $z_{n+1}$. Then
$r_n y-x_n$ is a Kummer boundary $\partial_n c$. Taking
$x_{n+1}=y-\partial_{n+1}c$ lifts $z_{n+1}$ and restricts to $x_n$.
This recursion gives a surjection $I(Y)\to T_\ell B(Y)$.

* [KummerLift](../../HodgeConjecture/Realization/Etale/KummerLift.lean)
  proves `EtaleTate.kummerObstruction_step` and `lift_kummerObstruction`,
  using `kummerStep`, `exists_kummerObstruction_iff`,
  `kummerObstruction_zero_iff` and `kummer_step`.
* [TorsionTower](../../HodgeConjecture/Realization/Etale/TorsionTower.lean)
  uses the existing `EtaleAdic.Tower`. In `Tate.one_tmul_eq_zero` a
  nonzero scalar annihilator factors as a unit times $\ell^k$.
  The identity $\ell^k z_{n+k}=z_n$ then forces every entry to vanish.
* [TateObstruction](../../HodgeConjecture/Realization/Etale/TateObstruction.lean)
  proves `EtaleTate.integralObstruction_surjective`,
  `rationalObstruction_surjective` and naturality for both maps.
* [DiagonalObstruction](../../HodgeConjecture/Realization/Etale/DiagonalObstruction.lean)
  uses [joint detection on the four charts](0092-kummer-charts.md)
  and denominator clearing to prove `EtaleRuling.rationalObstruction_zero_iff`.
  On $D$ the kernel is exactly $Kv$ by `diagonalObstruction_zero_iff`.
  To lift an obstruction killed by $d^*$, correct a rational lift $x$
  by subtracting $p_2^*d^*x$. Naturality preserves its obstruction
  and $d^*p_2^*=1$ kills its diagonal reading. This proves
  `diagonalObstruction_surjective`.

## What a counterexample would have to do

`RationalCorner ℓ` says $j_{00}^*x=0$ on $D$. The following conditions
are equivalent in Lean.

- `RationalCorner ℓ`, or equivalently $F=Kq$ by note 0095.
- $T_\ell B(X)=0$ by `rationalCorner_iff_tate`. The existing
  `rationalCorner_iff_all` upgrades the first-chart condition on $D$
  to all four chart conditions on $E(X)$.
- Injectivity of $d^*$ on $V_\ell B(X)$ or on $T_\ell B(X)$ by
  `rationalCorner_iff_tateKernel` and `rationalCorner_iff_integralTateKernel`.
- Absence of the following sequence by `rationalCorner_iff_no_signedTower`
  in [SignedTower](../../HodgeConjecture/Realization/Etale/SignedTower.lean).

A `SignedTowerWitness ℓ` is a sequence $z_n\in B(X)$ with

$$
 z_0=0,\quad z_1\ne 0,\quad \ell z_{n+1}=z_n,\quad
 d^*z_n=0,\quad s z_n=\varepsilon z_n\qquad(n\ge 0)
$$

for **one** $\varepsilon\in\{+1,-1\}$ throughout. For a general
sequence in the diagonal kernel take $z+sz$ and $z-sz$. If both
vanish, then $2z=0$. Cancellation is safe after rationalization, and
`Tate.one_tmul_eq_zero` brings the conclusion back to the integral
tower. At $\ell=2$ this avoids cancellation in a finite torsion group.
A sequence whose first nonzero term occurs later can be shifted so
that it starts with zero and its next term is nonzero.

The stronger `not_rationalCorner_iff_chart_orders` replaces $z_1\ne 0$
by the existence of **one chart** $j_{ij}$ such that

$$
 \operatorname{ord}\bigl(j_{ij}^*z_n\bigr)=\ell^n\qquad(n\ge 0).
$$

Indeed `detect_prime_torsion` supplies a chart detecting $z_1$. On that
same chart $\ell^{n-1}j_{ij}^*z_n=j_{ij}^*z_1\ne 0$ for $n\ge 1$,
whereas $\ell^n j_{ij}^*z_n=0$. Thus even a bound depending on each
individual compatible sequence on the affine plane would suffice
(`rationalCorner_of_plane_bounds`). No uniform bound on all finite
cohomology groups is required.

## Geometric exclusion over the complex numbers

**On paper.** Choose a primitive $\ell$th root of unity to identify
$\mu_\ell$ with the constant sheaf $\mathbf Z/\ell$. The affine plane
$P=\mathbf A^2_{\mathbf C}$ is smooth. Apply
[Milne, Lectures on Étale Cohomology, Theorem 21.1, p. 130](https://www.jmilne.org/math/CourseNotes/LEC.pdf#page=130)
to this plane in degree two. Only injectivity is used. The target
$H^2_{\rm sing}(\mathbf C^2,\mathbf Z/\ell)$ vanishes by contraction to
the origin. Hence $H^2(P_{\mathrm{ét}},\mu_\ell)=0$. Kummer exactness
gives $B(P)[\ell]=0$, contradicting the required chart order at $n=1$.
Consequently $F=Kq$ and $D=Kv$. This uses the comparison theorem on
one affine plane, with no calculation of the order on the surface.

**In Lean.** [SingularAb](../../HodgeConjecture/Realization/Betti/SingularAb.lean)
uses singular chains in the opposite category of abelian groups.
Coproducts there give products over the singular simplices after taking
opposites. `SingularAb.contractible` proves vanishing in positive
degrees with abelian coefficients using the point and homotopy
invariance. `planeH2_subsingleton` specializes to the stated finite
coefficients on $\mathbf C^2$.

[PlaneComparison](../../HodgeConjecture/Realization/Etale/PlaneComparison.lean)
takes the following data as arguments for a prime $\ell$.

```lean
(compare : EtaleTate.smallH ℓ 2 EtaleRuling.plane 1 →+ SingularAb.planeH2 ℓ)
(hi : Function.Injective compare)
```

Here the final `1` indexes the coefficient $\mu_{\ell^1}$.
`plane_torsion_zero_of_comparison` uses `EtaleTate.stageEquiv` and
Kummer exactness. `rationalCorner_of_plane_comparison` excludes the
sequence. `twisted_line_of_plane_comparison` concludes that every
$x\in F$ is $cq$ for a unique $c\in K$. The
[next note](0097-plane-injectivity.md) identifies the unique map in
this degree and proves injectivity from a countability input on affine
three-space. The equivalent signed
sequence criterion can also be attacked directly. This computation
concerns the split quadric and supplies no general Hodge theorem or
étale specialization map to the cone.

## Verification

The Lean declarations and regression checks are at
`8f905bf729337a3e8a557133d259c67141f48c46`.

Run `LEAN_NUM_THREADS=1 make LAKE='lake --no-cache' check-projective-line-transition`
from the repository root. The [audit](../ProjectiveLineTransitionVerification.lean)
includes the fixed space, the quotient, the tower obstruction and the
conditional theorem with the comparison input visible.

On 2026-12-30 the Lean 4.35.0 target passed 351 layer checks, a
4,649-job build, 33 verification examples, 152 named declaration checks
and 19 proof-dependency checks. The 66 additions since note 0095
include the newly public `EtaleRuling.tensor_expansion`. The allowed
axioms are `propext`, `Classical.choice` and `Quot.sound`. The audit
rejects dependencies on `EtaleLine.LineBound`,
`QuadricEtale.QuadricBound`, `QuadricEtale.PrimeQuadricBound` and
`QuadricEtale.SmallQuadricBound` at every checked endpoint. It traces
the conditional conclusion through the signed sequence, both sites,
Kummer exactness, homotopy invariance and the point calculation.
