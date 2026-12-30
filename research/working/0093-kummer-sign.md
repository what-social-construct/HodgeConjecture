# The sign of the Kummer and Mayer–Vietoris boundaries

Working note, 2026-12-30. [The chart calculation](0092-kummer-charts.md)
is at `67c691404c04182f41d48ae9e02b2ef0d1e460da` and its manuscript at
`23ad451ee69a9aa6d08514003c397fe2dd3eb3ba`.

The Lean sign comparison and its audit are at
`a97dfa1048da1275a05a3bec2587ad342072e7aa`.

## The sign is positive

Let $\ell$ be prime, $n\geq 0$, $m=\ell^n$, $L=\mathbf P^1_{\mathbf C}$
and $T=\mathbf G_{m,\mathbf C}$ the overlap of the two standard affine
charts. Take the first restriction minus the second in the cover
sequence. Write $\delta_F$ for its Mayer–Vietoris boundary with
coefficients $F$, and $\partial_m$ for the Kummer boundary. For every
unit $z$ on $T$, [KummerSign](../../HodgeConjecture/Realization/Etale/KummerSign.lean)
proves in $H^2(L_{\mathrm{ét}},\mu_m)$ that

$$
 \partial_m(\delta_{\mathbf G_m}z)=\delta_{\mu_m}(\partial_m z).
$$

In Lean this is `EtaleRuling.kummer_clutch`, with the cohomology
realized on the big site via `EtaleTate.stageEquiv`. For the Laurent
coordinate $t$ the common value is $\eta_n$. Its negative agrees with
it exactly when $m\mid 2$, by `EtaleLine.hyperplane_order`. Hence at
$\ell=2$ the two signs first differ modulo $4$. At $n=0$ both sides
are zero.

On $X=L\times_{\mathbf C} L$, set $w_n=\delta_{\mu_m}(\partial_m t)$.
Then `EtaleRuling.integralCycle_clutch` gives the equality

$$
  v_n = p_2^*w_n-p_1^*w_n.
$$

In the ordered Kummer basis of the four-chart kernel the coefficients
are $(-1,1)$. `EtaleRuling.integralCycle_rational` identifies the
rational extension of this family with `QuadricEtale.normalizedCycle`,
the value of `QuadricEtale.aVanishingCycle` on the rational hyperplane.

## Why the two constructions agree

Write $P_Y$ for the free abelian sheaf on the functor of points of
$Y$ on the absolute big étale site. Choose any complex schemes $Y,U$
in `Scheme.{0}`, a unit $z$ on $U$ and a class
$c\in\operatorname{Ext}^1(P_Y,P_U)$. Write products in path order.
The general statement `EtaleTate.kummer_precomp` is

$$
 \partial_m(c\,z)=c\,(\partial_m z).
$$

1. [KummerQuotient](../../HodgeConjecture/Realization/Etale/KummerQuotient.lean)
   constructs $0\to\mu_m\to\mathbf G_m\to Q_m\to0$ by a cokernel.
   The power map induces a monomorphism $Q_m\to\mathbf G_m$.
   On restriction to each complex scheme it is an isomorphism by
   small-site Kummer exactness. This avoids imposing local surjectivity
   on the absolute site in characteristics dividing $m$.
2. [BigSmallBoundary](../../HodgeConjecture/Realization/Etale/BigSmallBoundary.lean)
   transports postcomposition by the extension class $e_m$ to the
   connecting morphism for the restricted sequence.
   [BigSmallZero](../../HodgeConjecture/Realization/Etale/BigSmallZero.lean)
   checks that the degree-zero comparison sends a unit to that same
   section on the small site.
3. [KummerBoundary](../../HodgeConjecture/Realization/Etale/KummerBoundary.lean)
   applies naturality for the morphism to the usual Kummer sequence.
   Lift $z$ to $\widetilde z:P_U\to Q_m$. Then $c\,\widetilde z$
   lifts $c\,z$. The two products are
   $(c\,\widetilde z)\,e_m=c\,(\widetilde z\,e_m)$, by associativity.
   The two degree-one factors stay in the same order.
4. Take $Y=L$, $U=T$ and $c$ the class of the chart sequence.
   The maps in `EtaleLine.charts` and `EtalePair.sequence` agree
   definitionally for this cover. At level one the original
   `lineClass` and `kummerChart` agree coefficient by coefficient,
   including their chosen generators.

## Checked declarations

Names omit `HodgeConjecture.`.

- `EtaleCohomology` supplies `bigSmall_freeSections`, `bigSmall_postcomp`,
  `bigSmall_boundary` and `bijective_of_restrict_iso`.
- `EtaleTate` supplies `bigKummer`, `bigKummer_exact`, `quotientToUnits`,
  `quotientToUnits_mono`, `bigKummer_g_quotientToUnits`, `restrictBigKummer`,
  `restrict_quotientToUnits`, `stage_bigKummer_boundary`, `kummer_of_quotient`,
  `kummerUnits_of_quotient` and `kummer_precomp`.
- `EtaleRuling` supplies `clutchAt`, `kummer_clutch`, `integralHyperplane_clutch`,
  `integralHyperplane_neg_clutch_iff`, `multiples_clutch`, `lineClass_eq_kummerChart`,
  `signedChart_lineClass`, `signedChart_lineClass_val` and `integralCycle_clutch`.

## Scope and checks

The convention here fixes the sign of the two étale constructions.
Comparison with a separately constructed Picard class of
$\mathcal O(1)$ would still require tracking the trivializations.
The existing
[Čech calculation](../../HodgeConjecture/Realization/DeRham/ProjectiveLineChern.lean)
has `cechResidue_chernCoordinate` equal to one. The
[Chow calculation](../../HodgeConjecture/Realization/DeRham/ProjectiveLineCycleClass.lean)
identifies the infinity cycle with that class by `integralCycleClass_infinity`.
The [common transition calculation](0094-transition-chern.md) now
descends the étale clutching map to the same quotient. It compares
the two Chern images on every transition class.

The full rational diagonal kernel still requires
`EtaleRuling.RationalCorner ℓ` or an equivalent input. No étale
specialization to the cone is constructed.

Run `LEAN_NUM_THREADS=1 make LAKE='lake --no-cache' check-quadric-specialization`
from the repository root. The [audit](../QuadricSpecializationVerification.lean)
traces `integralCycle_clutch` through the two site comparisons, the quotient,
the Kummer boundaries and associativity. It excludes the line and surface
bounds, the cardinality of the two-chart kernel, the order computation
and the earlier subgroup comparison from that equality.

On 2026-12-30 the full Lean 4.35.0 target passed 332 layer checks, a
5,108-job build, 69 examples, 1,228 distinct named declaration checks
and 15 proof-dependency checks. The five new modules contribute 24
public declarations. The permitted axioms were `propext`,
`Classical.choice` and `Quot.sound`. The [manuscript](../../paper/main.pdf)
built with `latexmk -pdf main.tex`. The sign argument appears on page 70
and the declaration table on page 120 of the combined build with note 0094.
