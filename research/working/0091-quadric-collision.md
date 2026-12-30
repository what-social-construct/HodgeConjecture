# One collision test for the two rulings

Working note, 2026-12-30. This continues [the Laurent transition](0090-kummer-line.md)
from the Hodge revision `eff679a10f584f2aa402319beb5f5281f69b262a`.
The two Lean calculations and their joint audit are at
`34c2f3a222f8f61f73dfd07b79987cf70afd5c5f`.
The manuscript gives the chart argument after Corollary 5.13, before
using comparison. Lean names below omit `HodgeConjecture.` and, where
unqualified, `EtaleRuling.`.

## Precise target

Fix `(ℓ : ℕ) [Fact ℓ.Prime]`, including $\ell=2$. Write $L=\mathbf P^1_{\mathbf C}$,
$X=L\times L$, $D=\mathbf A^1_{\mathbf C}$ and $T=\mathbf G_m$ over $\mathbf C$.
Use $H(Y)=H^2(Y_{\mathrm{ét}},\mu_\ell)$ with pullbacks on the big site
(`E ℓ 2 Y`). The equivalence `EtaleTate.stageEquiv ℓ 2 Y 1` compares
its underlying group with the small site. The diagonal is $d:L\to X$.
The first product chart is $j(v,u)=(i(u),i(v))$, where $i:D\to L$ is
the X-chart. Thus $\pi(v,u)=v$ keeps the coordinate of the **second**
ruling. Write $q_1,q_2:D^2\times_D D^2\to D^2$ for the two projections
for $\pi$.

[QuadricCollision](../../HodgeConjecture/Realization/Etale/QuadricCollision.lean)
proves `kummerPair_surjective_iff_residualCollision`. Its right side
`ResidualCollision ℓ` is precisely

$$
  \forall x\in H(X),\quad d^*x=0\Longrightarrow
    q_1^*j^*x=q_2^*j^*x .
$$

The left side is `Function.Surjective (QuadricEtale.kummerPair ℓ 1)`,
using the specific classes defined from the Laurent transition in 0090.
The following are equivalent.

- `QuadricEtale.PrimeQuadricBound ℓ`, finiteness and order at most
  $\ell^2$ on the small site of $X$.
- `primeBound_iff_chartZero`, every class restricts to zero on all
  four product charts.
- `primeBound_iff_corner`, $j^*x=0$ for all $x\in H(X)$.
- `primeBound_iff_residualCollision`, the displayed collision condition.
- `primeBound_iff_signedChart` and `primeBound_iff_diagonal_card`,
  surjectivity of the signed chart map defined below, or equivalently
  $\#\ker d^*=\ell$ at this level. The positive right side excludes the
  infinite case in Lean's `Nat.card` convention.
- `primeBound_iff_planeObstruction`, the image in
  $H^2((D^2)_{\mathrm{ét}},\mathbf G_m)[\ell]$ of $j^*x$ is zero
  whenever $d^*x=0$.

The smallest missing statement in this calculation can be written
without the fiber product or the Kummer sequence.

```lean
open HodgeConjecture.EtaleRuling in
def ResidualChartGoal (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ x : E ℓ 2 quadric, res ℓ 2 Δ x = 0 → res ℓ 2 j₀ x = 0
```

This spelling of the **open goal** is local to this note. The checked `collision_iff_zero` identifies
it with the residual collision condition pointwise. It quantifies only
over restrictions of global classes in $\ker d^*$. A sufficient stronger
input is the absence of $\ell$-torsion in $H^2((D^2)_{\mathrm{ét}},\mathbf G_m)$
(`primeBound_of_plane_torsion_free`). The UFD argument only disposes of
degree one. The classical finite-coefficient comparison in the manuscript
has no Lean implementation in these modules.

## What the collision repo supplies

The sibling checkout `collision-ideals` is
[jacobian-collision-geometry at 5ce2064f139b95ed5b5c26b2a67ce91235414af7](https://github.com/what-social-construct/jacobian-collision-geometry/tree/5ce2064f139b95ed5b5c26b2a67ce91235414af7).
Its [polynomial equalizer](https://github.com/what-social-construct/jacobian-collision-geometry/blob/5ce2064f139b95ed5b5c26b2a67ce91235414af7/CollisionIdeals/Planar/Research/Vanishing/CollisionEqualizer.lean#L22)
`CollisionIdeals.Planar.collisionLeft_eq_collisionRight_iff_mem_imageAlgebra`
uses a planar Keller map and tests membership in its image algebra by
agreement on pairs with the same image. Its
[residual ideal decomposition](https://github.com/what-social-construct/jacobian-collision-geometry/blob/5ce2064f139b95ed5b5c26b2a67ce91235414af7/CollisionIdeals/Planar/AffineResidualDecomposition.lean)
also assumes a marked power basis. The projection $\pi$ here has an
affine line as fiber. Its diagonal in the fiber product is closed and
is not open. The polynomial and clopen decompositions do not apply.
No dependency on that repository was added.

Here the section gives the equalizer calculation. For any split map
$p:U\to V$ with $ps=1$, `collision_iff_graph` proves in each degree
that the two pullbacks of $y$ to $U\times_V U$ agree iff $y=p^*s^*y$.
Pull back along $(1,sp)$ for one implication and use the defining square
for the other. Taking $s(v)=(v,v)$ gives `collision_iff`, namely
$j^*x=\pi^*i^*d^*x$.

The projector $r(x)=x-p_2^*d^*x$ satisfies $d^*r(x)=0$ and $r^2=r$
(`diagonal_residual`, `residual_idempotent`). It fixes every element
of $\ker d^*$. The collision condition for $x$ is exactly $j^*r(x)=0$
(`collision_iff_residual_zero`). Thus testing the diagonal kernel suffices
for testing every class. Applying the test to $p_1^*a$ and evaluating
at $u=1$ gives $i^*a=0$ because the constant map factors through a point.
Consequently $j^*x=0$ for every $x$.
[ChartExchange](../../HodgeConjecture/Realization/Etale/ChartExchange.lean)
glues inversion over $\mathbf C$. Its independent actions on each factor
transport this universal statement to all four charts. The independent
actions need not preserve the diagonal.

## Counting the joint kernels without the surface estimate

Let $K\subseteq H(L)$ denote the kernel of restriction to both charts.
Write $J\subseteq H(X)$ for the analogous joint kernel on four planes.

$$
 \# K=\ell,\quad J=p_1^*K\oplus p_2^*K,\quad \#J=\ell^2,\qquad
 J\cap\ker d^*=\{p_2^*a-p_1^*a:a\in K\},\quad \#(J\cap\ker d^*)=\ell.
$$

1. [AffineUnitUFD](../../HodgeConjecture/Realization/Etale/AffineUnitUFD.lean)
   proves `EtaleLine.affine_ufd` for a domain in `CommRingCat.{0}` with
   `UniqueFactorizationMonoid`. For faithfully flat descent, the cocycle
   and its inverse define inverse submodules. Triviality of the Picard
   group gives a unit generator. The PID theorem follows by specialization.
2. [AffineCohomology](../../HodgeConjecture/Realization/Etale/AffineCohomology.lean)
   proves `chart_first`, `punctured_injective`, `cylinder_first` and
   `cylinder_generated` by Kummer exactness and Laurent unit calculations.
   Restrictions to the torus detect the cylinder classes.
   [OverlapCohomology](../../HodgeConjecture/Realization/Etale/OverlapCohomology.lean)
   bounds degree one on $B\times T$ by $\ell$ for $B=D,L$.
3. [PairCohomology](../../HodgeConjecture/Realization/Etale/PairCohomology.lean)
   gives the Mayer–Vietoris boundary and its image for a pullback square
   of monomorphisms covering in the étale topology.
   [RelativeLineKernel](../../HodgeConjecture/Realization/Etale/RelativeLineKernel.lean)
   proves `lineKernel_card` and `liftLine_injective`. For $B=D,L$,
   `liftLine_affine` and `liftLine_projective` give surjectivity onto
   the two-chart kernel on $B\times L$ by the overlap bound.
4. [QuadricCharts](../../HodgeConjecture/Realization/Etale/QuadricCharts.lean)
   proves `chartPair_injective`, `chartZero_iff` and `chartZero_card`.
   Evaluation at $1$ on the overlap identifies the first ruling input
   on the two strips, and subtraction leaves a second ruling pullback.
   [SignedChart](../../HodgeConjecture/Realization/Etale/SignedChart.lean)
   proves `signedChart_iff` with a unique $a\in K$ for each element of
   $J\cap\ker d^*$, and `signedChart_card` counts this kernel.
5. [PlaneObstruction](../../HodgeConjecture/Realization/Etale/PlaneObstruction.lean)
   applies `EtaleTate.kummerObstruction_zero_iff` and
   `EtaleTate.exists_kummerObstruction_iff` from
   [KummerObstruction](../../HodgeConjecture/Realization/Etale/KummerObstruction.lean).
   The first cohomology of units on the plane vanishes. The obstruction
   of $j^*x$ is therefore zero precisely when $j^*x=0$.
   `collision_iff_obstruction` applies this to $r(x)$.

The order count uses a Mayer–Vietoris boundary of degree-one Kummer
classes. It does not identify that boundary with the Kummer boundary
of the degree-one clutching class or determine the sign of such a
comparison. The equivalence with generation by the two particular
Kummer classes uses their independent order calculation and the size
of the target. No injectivity conjecture for general cycle classes is
used. Given `ResidualCollision ℓ`, `normalized_vanishing_line_of_collision`
yields the full rational line generated by `QuadricEtale.normalizedCycle ℓ`,
with the convention of `aVanishingCycle`. This concerns diagonal
restriction on the smooth quadric.

## Comparing the two choices of class

For the compatible tower, the Kummer class $\eta_n$ has exact order
$\ell^n$ and fixes a nonzero rational normalization. For the finite
collision test, the signed chart map directly describes $J\cap\ker d^*$.
These two uses can be compared without assuming the surface bound.

[The chart comparison](0092-kummer-charts.md) proves $\eta_1\in K$ by
vanishing on both affine charts. Thus $\langle\eta_1\rangle=K$ and the
two signed subgroups agree modulo $\ell$. The result extends to all
finite levels, compatible families and rational coefficients within the
joint chart kernel. The exclusion of further classes in $\ker d^*$ remains
open in Lean.

## Verification

Run `LEAN_NUM_THREADS=1 make LAKE='lake --no-cache' check-quadric-specialization`
from the repository root. The [audit](../QuadricSpecializationVerification.lean)
checks the proof dependencies from the final conditional line theorem
back through the collision test, chart exchange, Mayer–Vietoris boundary
and UFD calculation. A separate check traces the sufficient torsion
criterion through Kummer exactness.

At `34c2f3a` on 2026-12-30 the Lean 4.35.0 target passed 320 layer checks,
a 5,096-job build, 57 examples, 1,153 distinct named declaration audits
and 13 proof-dependency checks. The permitted axioms were `propext`,
`Classical.choice` and `Quot.sound`. The 163 additions to the audit
cover the 16 new modules and `EtaleLine.cechOneTrivial_of_ufd`.
The [manuscript at this checkpoint](https://github.com/what-social-construct/HodgeConjecture/blob/ad33d4d1fd5a5a45d508c105146bf7c3ed6f1d20/paper/main.pdf) built with `latexmk -pdf main.tex`.
The chart argument appears on pages 69–70 and the declaration table
on page 117 in this build.
