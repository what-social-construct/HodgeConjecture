# A Kummer class for §5.5

Working note, 2026-12-30. This calculation follows [the signed ruling](0088-etale-diagonal.md)
at `5c473b1b6a4709de7061578e3d9197e47fa416d3` and [the site comparison](0089-etale-sites.md)
at `e4cd71b48f9c28581632c06c52fc081306877371`. The starting manuscript and
verification record are at `eff679a10f584f2aa402319beb5f5281f69b262a`.
The Lean declarations and final joint audit are at
`34c2f3a222f8f61f73dfd07b79987cf70afd5c5f`.
[The next calculation](0091-quadric-collision.md) generalizes the PID
descent below to UFDs and reduces the remaining surface bound to one
chart on the diagonal kernel. The verification numbers and page references
below describe the earlier Kummer calculation.
Lean names omit `HodgeConjecture.`.

## Which class vanishes, and where?

Fix any prime $\ell$, including $2$. Write $L=\mathbf P^1_{\mathbf C}$,
$X=L\times_{\mathbf C}L$, $d(t)=(t,t)$, $s(t)=(0,t)$ and
$\tau(x,y)=(y,x)$. Put

$$
 B_n(Y)=H^2(Y_{\mathrm{ét}},\mu_{\ell^n}),\qquad
 E(Y)=\mathbf Q_\ell\otimes_{\mathbf Z_\ell}\varprojlim_n B_n(Y).
$$

The comparison in note 0089 transports these groups to the big site
for scheme pullbacks. Let $h$ be the Mayer–Vietoris boundary of the
Laurent coordinate $t$ using the first restriction minus the second.
Let $\eta_n$ be the Kummer boundary of $h$. Write $u=1\otimes(\eta_n)_n$.
The [line calculation](../../HodgeConjecture/Realization/Etale/LineKummer.lean)
and [quadric calculation](../../HodgeConjecture/Realization/Etale/QuadricKummer.lean)
give the following **without a cardinality hypothesis**.

- `EtaleLine.integralHyperplane` defines the family using
  `EtaleTate.firstChern`. For all $n,k\in\mathbf N$,
  `EtaleLine.hyperplane_order` says $k\eta_n=0\iff\ell^n\mid k$.
  At $n=0$ the group is trivial.
- `EtaleLine.rationalHyperplane_ne_zero` proves $u\ne0$.
  The [adic argument](../../HodgeConjecture/Realization/Etale/AdicOrder.lean)
  uses the injectivity of $a\mapsto a\eta_n$ on $\mathbf Z/\ell^n$
  at every level. Any annihilator in $\mathbf Z_\ell$ reduces to zero
  everywhere, so localization preserves this class.
- `QuadricEtale.normalizedCycle` is
  `aVanishingCycle ℓ (EtaleLine.rationalHyperplane ℓ)`. For
  $v=p_2^*u-p_1^*u$, `normalizedCycle_ne_zero` and
  `normalizedCycle_properties` prove

$$
 v\ne0,\qquad d^*v=0,\qquad \tau^*v=-v,\qquad s^*v=u,\qquad P_\ell v=v .
$$

Here $P_\ell$ is the signed projector from note 0088. Restriction to
the fixed locus forgets a class detected by the section. This is a
statement on the smooth fiber. No étale specialization to the cone
or vanishing modulo algebraic classes is inferred.

## Dependencies of the construction

1. [KummerCover](../../HodgeConjecture/Realization/Etale/KummerCover.lean)
   proves `EtaleTate.Kummer.exists_finite_cover`. For any
   `Y : Scheme.{0}`, $m>0$ invertible in $\Gamma(Y,\mathcal O_Y)$
   and unit $a$, adjoining a root of $T^m-a$ and pulling back along
   affinization gives a finite étale surjection carrying an $m$th root.
   For $Y\to\operatorname{Spec}\mathbf C$ this works for every $m>0$.
   [KummerSequence](../../HodgeConjecture/Realization/Etale/KummerSequence.lean)
   combines local surjectivity with the sectionwise kernel.
   `EtaleTate.kummerSequence_exact` proves short exactness on the small
   site. [KummerClass](../../HodgeConjecture/Realization/Etale/KummerClass.lean)
   gives `kummer_step` by naturality for the morphism of sequences
   $(z\mapsto z^\ell,z\mapsto z^\ell,\mathrm{id})$. For $x$ in big-site
   $H^1(Y,\mathbf G_m)$, `kummer_zero_iff` says
   $\partial_{\ell^n}x=0\iff\exists y,\ \ell^n y=x$.
2. [AffineLifts](../../HodgeConjecture/Realization/Etale/AffineLifts.lean)
   proves that a section over an affine lifts through a sheaf epimorphism
   after a single étale affine surjection. The local sections glue on
   a finite disjoint union of affines. The original covering sieve need
   not contain the disjoint union map.
   [FirstCohomology](../../HodgeConjecture/Realization/Etale/FirstCohomology.lean)
   uses such lifts in an injective presentation. A coboundary corrects
   the lift so it descends.
3. For a faithfully flat $R$-algebra $S$ over a PID,
   [UnitDescent](../../HodgeConjecture/Realization/Etale/UnitDescent.lean)
   proves `EtaleTate.UnitDescent.exists_unit_of_cocycle`. If
   $c\in(S\otimes_R S)^\times$ satisfies $c_{12}c_{23}=c_{13}$, there
   is $b\in S^\times$ with $c(b\otimes1)=1\otimes b$.
   [AffineUnitCocycle](../../HodgeConjecture/Realization/Etale/AffineUnitCocycle.lean)
   transports this equation across the affine pullback isomorphism.
   Thus [EtaleLine.affine_pid](../../HodgeConjecture/Realization/Etale/AffineUnitVanishing.lean)
   proves $H^1(\operatorname{Spec}R,\mathbf G_m)=0$ for every
   `R : CommRingCat.{0}` with `IsDomain R` and `IsPrincipalIdealRing R`.
4. [LineClutch](../../HodgeConjecture/Realization/Etale/LineClutch.lean)
   constructs the short exact sequence of free sheaves for the actual
   charts. `EtaleLine.dvd_of_nsmul_hyperplane` needs only absence of
   $m$-torsion on a chart. If $mz=kh$, the chart restrictions of $z$
   vanish. Thus $z$ comes from a Laurent unit $f$ with $f^m=b t^k$
   for a nonzero constant $b$. Clearing denominators gives $m\mid k$.
   `chart_subsingleton` discharges the chart hypothesis for $\mathbf C[t]$.

## What remains to prove in Lean

For the line alone it suffices that $B_1(L)$ is finite of order at most
$\ell$. Then `EtaleLine.lineBound_of_prime` and `EtaleLine.coordinates`
give all the compatible cyclic coordinates, taking $\eta_n$ to one.
For the quadric there is a **single sufficient input** for this and the
entire kernel calculation.

$$
 \texttt{PrimeQuadricBound}\ \ell
 \quad\Longleftrightarrow\quad
 B_1(X)\text{ is finite and }\# B_1(X)\le\ell^2 .
$$

- For any complex scheme in the stated universe, any degree $i$ and
  $b\in\mathbf N$, `EtaleTate.smallH_bound` propagates finiteness and
  an upper bound $b$ for $H^i(\mu_\ell)$ to $b^n$ for $H^i(\mu_{\ell^n})$.
  [RootsSequence](../../HodgeConjecture/Realization/Etale/RootsSequence.lean)
  supplies the short exact sequence with maps inclusion and $\ell$th
  power. [TowerBound](../../HodgeConjecture/Realization/Etale/TowerBound.lean)
  uses exactness only at the middle cohomology group.
- `QuadricEtale.kummerPair_injective` embeds
  $(\mathbf Z/\ell^n)^2$ by $(a,b)\mapsto p_1^*(a\eta_n)+p_2^*(b\eta_n)$.
  The sections split the entire map $B_n(L)^2\to B_n(X)$,
  so the surface bound forces the matching bound on $L$.
  `lineBound_of_quadric` and `kummerPair_bijective` then give all
  the coordinates. In [QuadricPrime](../../HodgeConjecture/Realization/Etale/QuadricPrime.lean),
  `smallQuadricBound_iff_prime` reduces the old surface hypothesis to
  level one. Equivalently, `primeBound_iff_kummerPair_surjective` asks
  just for surjectivity of the displayed pair **modulo $\ell$**.
- `QuadricEtale.normalized_vanishing_line_of_prime` yields, under this input,

$$
 \operatorname{im}(\tau^*-1)=\ker d^*=\mathbf Q_\ell v,\qquad v\ne0.
$$

The finite-coefficient comparison used after Corollary 5.13 in the
[manuscript](../../paper/main.tex) supplies the estimate on paper.
There is no independent proof of `PrimeQuadricBound` in these modules.
The equivalent generation target, with all parameters shown, is

```lean
∀ (ℓ : ℕ) [Fact ℓ.Prime], Function.Surjective (HodgeConjecture.QuadricEtale.kummerPair ℓ 1)
```

This is an open proposition. Injectivity of this same map is already
checked at every level.

## Comparison and scope

[QuadricKummerComparison](../../HodgeConjecture/Realization/Etale/QuadricKummerComparison.lean)
uses the existing map $C_u$ defined on Betti ruling coordinates.
`QuadricBettiEtale.normalized_delta` sends $1\otimes\delta$ to $v$,
`normalized_injective` proves injectivity after scalar extension and
`normalized_preimage_kernel` gives $C_u^{-1}(\ker d^*)=\ker(\mathrm{sp}\circ R)$
over $\mathbf Q$. These are unconditional. `normalized_bijective` uses
`PrimeQuadricBound`. The normalization is by the explicit Laurent transition.
Comparing its sign with a separate Picard construction of $\mathcal O(1)$
and identifying this ruling map with an Artin comparison on cycle classes
remain separate tasks.

## Verification

Run `LEAN_NUM_THREADS=1 make LAKE='lake --no-cache' check-quadric-specialization`
from the repository root. The [focused audit](../QuadricSpecializationVerification.lean)
checks the affine descent and Kummer dependencies of nonvanishing,
the split injection used in the line bound and the coefficient sequence
used in the reduction to level one.

With Lean 4.35.0, the 304 import checks, 5,070-job build, 49 examples
and 11 proof-dependency checks passed. The audit checked 990 distinct
declarations, including the 136 public names in the 19 modules of
this calculation. The only permitted axioms were `propext`,
`Classical.choice` and `Quot.sound`. The manuscript build with
`latexmk -pdf main.tex` also passed. Section 5.5 and the declaration
table are on pages 67–69 and 117 of this build.
