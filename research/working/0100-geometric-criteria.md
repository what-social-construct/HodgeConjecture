# Local cycle classes, comparison and independent detection

Working record for 2026-12-31. Based on
`9769d4f1582acc2aaec095bc7f6570d972ac9f5a` in the research checkout.
The conditional submission is maintained in a separate checkout.

The [classical statement](https://www.claymath.org/wp-content/uploads/2022/06/hodge.pdf#page=2)
asks for the geometric cycle classes. The formal target fixes rational
singular cohomology, the analytic comparison and the filtration before
specifying the map out of rational Chow. This checkpoint constructs parts of
that map and proves a sufficient criterion in the other degrees. The Hodge
conjecture remains open.

## Reading order

Start with
[GeometricHodgeCriteria](../../HodgeConjecture/Realization/GeometricHodgeCriteria.lean).
In the namespace `HodgeConjecture.GeometricHodge` the new endpoint is

~~~lean
theorem statement_of_traces_and_periods
    (A : ∀ (V : Variety) (p : ℕ), p < V.dim → LocalData V.map V.dim p)
    (paths : ∀ V : Variety, ComponentPaths V.map)
    (tests : ∀ (V : Variety) (p : ℕ) (h : p < V.dim),
      PeriodTest V.map V.dim p (A V p h).traces) :
    Statement (fromLocalData A)
~~~

Here the index $p$ in the two data families denotes **codimension $p+1$**.
The conclusion quantifies over all codimensions. See
[GeometricCycleFamily](../../HodgeConjecture/Realization/GeometricCycleFamily.lean)
for the three branches. No global linear map, inclusion in its range or
invariant-functional detection is a field of either input.

| Codimension $c$ | Map on $\mathrm{CH}_{d-c}(X)_{\mathbf Q}$ | Remaining condition for the target |
| --- | --- | --- |
| $0$ | Component multiplicities give indicator classes in $H^0$. | Any two complex points of each algebraic component are joined by a path. |
| $1\le c\le d$ | Normalize a supported generator and descend by componentwise residues. | Local construction and the period bounds below. |
| $c>d$ | The source is zero. | None on a projective variety. Both the Chow group and the tested subspace vanish. |

### The endpoints

[GeometricCycleZero](../../HodgeConjecture/Realization/GeometricCycleZero.lean)
uses étale charts to identify the degrees of generic points.
[GeometricCycleZeroComponents](../../HodgeConjecture/Realization/GeometricCycleZeroComponents.lean)
shows the maximal supports are open and closed. Their indicator functions
give actual singular cocycles. In
[GeometricCycleZeroLift](../../HodgeConjecture/Realization/GeometricCycleZeroLift.lean)
one evaluation per component recovers the Chow coefficients. Empty and
disconnected schemes are allowed.

- `componentCycleZero_normalized`, `componentCycleZero_respectsSupports` and
  `componentCycleZero_injective` need only a Noetherian source smooth of
  relative dimension $d$ and locally of finite type over $\mathbf C$.
- `at_zero_iff_componentPaths` is exact. Two different path components
  inside one algebraic component give a separating singular zero-cocycle.
  In the other direction `reconstructZero_rightInverse` gives the Chow witness.
  These paths also imply `finite_betti_zero` and hence comparison in degree zero.
- `at_zeroDimensional` proves the target in **all codimensions** for smooth
  zero-dimensional schemes under those same scheme hypotheses. There is no
  extra path, topology, finite Betti dimension or cycle-map input.
- [GeometricAboveDimension](../../HodgeConjecture/Realization/GeometricAboveDimension.lean)
  proves `chow_subsingleton_of_dim_lt` from signed dimensions and
  `hodgeClasses_eq_bot_of_dim_lt` from vanishing of high alternating forms.
  For the latter result Hausdorffness and second countability are discharged
  by projectivity.

## Comparison before cycles

Let $H=H^n_B(X,\mathbf Q)$ and $K$ be holomorphic de Rham hypercohomology
in degree $n$. The map is the original one in the definition of the target.

$$
\begin{array}{ccc}
\mathbf C\otimes_{\mathbf Q}H &\xrightarrow{\quad b\quad}& K\\
\cup && \cup\\
b^{-1}(F^qK)&\longrightarrow& F^qK
\end{array}
$$

[ProjectiveComparison](../../HodgeConjecture/Realization/DeRham/ProjectiveComparison.lean)
proves `Variety.comparison_injective` in every degree and
`Variety.comparison_bijective` when $H$ is finite dimensional over $\mathbf Q$.
A common affine neighborhood separates two points and a finite cover
supplies second countability. Local compactness follows from smooth charts.

The proof of injectivity goes through
[coefficient projections](../../HodgeConjecture/Realization/DeRham/AnalyticCoefficientProjection.lean).
For each $\mathbf Q$-linear $\lambda:\mathbf C\to\mathbf Q$, the map induced
by projection on derived constant sheaves sends $b(c\otimes x)$ to
$\lambda(c)x$. This detects all tensor coefficients. The calculation uses
[naturality](../../HodgeConjecture/Realization/DeRham/AnalyticScalarNaturality.lean)
and [termwise scalar multiplication on resolutions](../../HodgeConjecture/Realization/DeRham/ConstantCohomologyScalars.lean).
An independent cochain comparison supplies equality of dimensions in
the finite case. The proof does not identify the two maps term by term.

In even degree $2p$, [comparison_filtration](../../HodgeConjecture/Realization/GeometricFilteredComparison.lean)
proves surjectivity on every filtered step under the same finiteness condition.
[HypercohomologyBounds](../../HodgeConjecture/Realization/DeRham/HypercohomologyBounds.lean)
and [pureZero](../../HodgeConjecture/Realization/DeRham/AnalyticComparisonRankOne.lean)
give the upper truncation bound and purity in degree zero.

For positive degree, `opposed_of_tests` reduces opposition to $1\le q\le p$.
In each such pair $F^q,\overline{F^{2p+1-q}}$ one must show disjointness
and that the sum of their complex dimensions is at least the ambient
dimension. Conjugation supplies the other half. Under those conditions
`mem_piece_iff` identifies the test with the $(p,p)$ piece of the resulting
pure structure. The analytic estimates, finite Betti dimension in general,
and comparison with the classical period normalization still need proofs.

## Positive codimension

Write $m=2c$, $n=d-c$, and let $W$ be a degree-$n$ integral support.
The new [oriented construction](../../HodgeConjecture/Realization/OrientedCycleClass.lean)
uses a coordinate $e_W:H^m_W(X,\mathbf Q)\simeq\mathbf Q$ on singular
cohomology supported on the complex points of $W$. For a geometric
cycle map the complex orientation must give $e_W^{-1}(1)$. An arbitrary
linear equivalence alone does not certify that normalization.

$$
H^m_W(X,\mathbf Q)\xrightarrow{\mathrm{forget}} H^m_B(X,\mathbf Q)
  \xrightarrow{\mathrm{res}} H^m_B(X\setminus W,\mathbf Q).
$$

- `traceOfRemoval` reduces the relative trace to the remaining stratum
  if lower supports vanish in degrees $m,m+1$.
- `ker_away` identifies the restriction kernel with the span of the
  absolute image $u_W$ of $e_W^{-1}(1)$ using exactness of the pair.
  That span may be zero. The argument precedes descent to Chow.
- `ofTraces` descends the units by the existing
  [component residue criterion](../../HodgeConjecture/Realization/LocalCycleClass.lean).
  The inputs are lower-support vanishing in degree $m$ and one complement
  class per principal divisor with all its prescribed component residues.
  `lift_away` gives an actual $a[W]$ with the requested absolute class.
  Neither the period test nor a hypothesis of Chow surjectivity enters.

For detection let $P$ be the rational embedding into the complexified
Betti group followed by the quotient by $F^c$ of the pulled-back
filtration. [GeometricPeriodTests](../../HodgeConjecture/Realization/GeometricPeriodTests.lean)
proves $\ker P=E$, the rational Hodge subspace. Select $r$ supports with
independent $u_i$ and $Pu_i=0$, and $s$ rational Betti vectors $v_j$ with
$\{Pv_j\}$ independent **over $\mathbf Q$**. If the rational Betti group
is finite dimensional and $b_{2c}\le r+s$, then

$$
r\le\dim_{\mathbf Q}\ker P
=b_{2c}-\dim_{\mathbf Q}\operatorname{im}P\le b_{2c}-s\le r.
$$

Thus $E$ is the span of the $u_i$. For operators with $T_i u_i=-u_i$,
every common invariant functional vanishes there. This is
[PeriodDetection.detect](../../HodgeConjecture/LinearAlgebra/PeriodDetection.lean).
The endpoint `at_of_periods` uses the span equality directly. The rank
calculation supplies a way to verify coverage when periods are accessible.
Finding enough such supports and certifying rational independence in
general is still a central difficulty. Counting complex Hodge numbers
alone does not establish these rational conditions.

## Independent geometric checks

[On the projective line](../../HodgeConjecture/Realization/ProjectiveLineOrientationTests.lean)
the transported local Thom units and the actual principal-degree formula
give traces and residues for every point. `cl_eq` identifies the descended
map with the ordinary degree-normalized map. Conjugation acts by $-1$
in degree two. The invariant-functional test and the lift on any chosen
point imply `target`.

For a collapse of a closed image $i(T)$ in $X$ with a neighborhood whose
inclusion factors through $i$ up to homotopy,
[PinchDescent.push_kernel](../../HodgeConjecture/Realization/Betti/PinchKernel.lean)
gives $\ker q_*=\operatorname{im}i_*$ on rational singular homology in
each positive degree, with the target identified with $X/i(T)$.
[On the quadric](../../HodgeConjecture/Realization/Betti/GeometricTests.lean)
the graph neighborhood supplies this homotopy. `detect` uses a chart
calculation and one ruling. `signed_section` lifts the kernel by the
difference of the two rulings. These computations use the whole ambient
Betti group and give no general purity or generation theorem.

## Reproduction

Run `make check-geometric-criteria` at the repository root with the pinned
Lean toolchain. The [audit](../GeometricCriteriaVerification.lean) checks
axioms and traverses proof dependencies for the general criterion, the
comparison and both examples. In particular the examples must avoid the
older cycle-map surjectivity proofs. No Axiom/Stacks build is required.

The local run on 2026-12-31 used Lean 4.35.0, Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679` and
`LEAN_NUM_THREADS=2 make check-geometric-criteria LAKE='lake --no-cache'`.
It passed 377 import checks, a 4,990-job build with existing dependencies
reused, the 45-declaration axiom audit and four transitive dependency
checks. The allowed axioms were `propext`, `Classical.choice` and
`Quot.sound`. This verifies the named statements with their displayed
hypotheses. It does not certify those hypotheses for every variety.
