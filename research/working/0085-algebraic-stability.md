# When flips and reversal preserve algebraicity

Working note, 2026-12-27. Stability test at [0e1142f](https://github.com/what-social-construct/HodgeConjecture/commit/0e1142f8afe843ef45cd169d4316eef94b73dd25). Follow-up to the
[toric readings](0084-toric-readings.md) on base
[950fc10](https://github.com/what-social-construct/HodgeConjecture/commit/950fc107d8fd5012e984c0d15865584c66bfad0f).

There are two useful levels of comparison. Agreement on the selected
signed probes **modulo algebraic classes** suffices to reduce the
covered Hodge target to one cycle. **Exact agreement** also gives
formulas to recover the signed representatives from that cycle. Both
levels can be tested on the quadric.

## What has to be stable?

Use the rational split Chow algebra $M$ over a field $K$ and a finite
label type $I$ with decidable equality in the same universe. Write
$R$ for the zero-diagonal subspace, $F_i$ for conjugation by the
single-label sign change, and $\sigma$ for transpose. Assume $U\le R$
is stable under all these maps. For rational linear $L:M\to H$ and
$c:Z\to H$ put

$$
 A=\operatorname{im}c,\qquad V=U\cap L^{-1}A,\qquad N=U\cap\ker L.
$$

A pair $(x,z)$ is matched if $x\in U$ and $cz=Lx$.
[ToricAlgebraicStability](../../HodgeConjecture/Realization/Chow/ToricAlgebraicStability.lean)
proves the following in `ToricTransport`.

* `stable_iff_move`. Choose a linear $s:H\to Z$ with $cs|_A=1$.
  For the section `sectionMap`, all generators take matched pairs to
  matched pairs exactly when $V$ is stable. The formula is
  $(x,z)\mapsto(gx,z+s(Lgx-Lx))$. The map `move` preserves identities
  and composition on the full product for any $s$. Applying a quotient
  $q$ to the second coordinate replaces $s$ by $qs$ (`move_natural`).
* `stable_iff_obstruction`. Stability of $V$ is equivalent to the
  existence of linear operators on $H/A$ intertwining each generator
  with $x\mapsto [Lx]$ on $U$.
* `exists_compatible_iff`. There are linear operators $g_Z$ on $Z$
  satisfying $c(g_Zz)=L(gx)$ for **every** matched pair exactly when
  both $N$ and $V$ are stable. The construction uses chosen sections.
  It gives no canonical action or group relations on all of $Z$.

For the distinction take $I=\{0,1\}$, $K=\mathbb Q$, $U=R$, $c=1$
on $\mathbb Q$ and $L$ the row 1, column 0 entry. Then $V=R$. The pair
$(E_{10},0)$ moves to $(E_{01},1)$ under reversal. No linear operator
on the second coordinate alone can send $0$ to $1$.

## Operators on cycles

For raw rational cycles $Z$, their Chow quotient $q:Z\to C$ and
$\mathrm{cl}:C\to H$, take $c=\mathrm{cl}\,q$.
[CycleOperators.actions](../../HodgeConjecture/Realization/CycleOperators.lean)
is the rational subalgebra of triples $P$ satisfying

$$
 qP_Z=P_Cq,\qquad \mathrm{cl}\,P_C=P_H\,\mathrm{cl}.
$$

Thus $P_Z$ preserves rational equivalence and $P_H$ preserves the
cycle image. The definition accepts arbitrary compatible linear
triples. Two constructors supply geometric examples.

* `ofClopen` uses complementary open immersions $i,j$ into a Noetherian
  scheme over $\mathbb C$. For any dimension function and degree $n$,
  [ClopenReflection](../../HodgeConjecture/Realization/ClopenReflection.lean)
  uses $1-2i_*i^*$ on cycles and Chow, with the corresponding projection
  on Betti cohomology of degree $m$. The square with $\mathrm{cl}$ uses
  `OpenCycleClass.RespectsSupports`. The sign is negative on $i$ and
  positive on $j$ (`chow_restrict`, `betti_restrict`), with no equality
  of components required. For empty $j$ it is negation on Chow
  (`chow_empty_complement`). On a connected scheme clopen reflections
  alone can only give scalar signs.
* `ofInvolution` uses an automorphism $e$ over $\mathbb C$ preserving
  degree on integral supports of a Noetherian scheme. For the canonical
  grading, `InvolutionCycleClass.degree` in the Hodge application proves
  this from local finite type. The maps are $e_*$ on raw cycles and Chow
  and $e^*$ on Betti cohomology. With $e^2=1$ all three square to the
  identity. [InvolutionCycleClass.commutes_iff](../../HodgeConjecture/Realization/InvolutionCycleClass.lean)
  says their realization square holds exactly when
  $\mathrm{cl}[eW]=e^*\mathrm{cl}[W]$ for each integral degree-$n$
  support $W$. For an arbitrary automorphism this condition is an
  explicit hypothesis. In the involutive case image and inverse image
  of the support agree.

For $m=k+1$ and an involution, `ofResidues_commutes_iff` assumes
relative representatives $\tau$ satisfying `HasResidues` for principal
relations. The square is then equivalent to
$\tau(eW)-e^*\tau(W)\in\operatorname{im}\partial_{eW}$ for every $W$,
where the boundary starts in degree $k$ on the complement of $eW$.
This isolates a local compatibility test for a proposed realization.

## Testing selected lines and recovering cycles

Fix triples $P_g$ for $g=F_i,\sigma$. Only test $b\in U$ of the form
$Q_{ij}=-(E_{ij}+E_{ji})$ or $C_{ij}=E_{ji}-E_{ij}$ for $i\ne j$.
In [ToricGeometricStability](../../HodgeConjecture/Realization/ToricGeometricStability.lean)
use $A=\operatorname{im}\mathrm{cl}$.

* `OnProbesMod` asks for $P_{g,H}Lb-Lgb\in A$.
  `stable_of_probes_mod` gives stability of $V$. Indeed the composite
  of the difference with the quotient by $A$ vanishes on a spanning
  set for $U$ by `stable_eq_span`. Each $P_{g,H}$ preserves $A$.
* `OnProbes` asks for $P_{g,H}Lb=Lgb$.
  `stable_of_probes` gives stability of $N$ and $V$.
  `raw_compatible_of_probes` and `chow_compatible_of_probes` give the
  exact squares on every matched pair. The hypotheses only control the
  action on $L(U)$.

For $x\in U$ with $cz=Lx$, set $D=(1-P_{F_i,Z})(1-P_{F_j,Z})z$.
Under exact comparison, [ToricSampleCycles](../../HodgeConjecture/Realization/Chow/ToricSampleCycles.lean)
gives

$$
 c\left(\frac{D+P_{\sigma,Z}D}{8s_{ij}(x)}\right)=LQ_{ij},\qquad
 c\left(\frac{D-P_{\sigma,Z}D}{8a_{ij}(x)}\right)=LC_{ij}.
$$

Here $i\ne j$, $s_{ij}=-(x_{ij}+x_{ji})/2$ and
$a_{ij}=(x_{ij}-x_{ji})/2$. Each formula needs just its own denominator
nonzero (`realize_quadraticLift`, `realize_cubicLift`). Both constructions
commute with $q$ (`lifts_natural`). Given intertwining along a surjective
$q$, exact compatibility is equivalent before and after passing to
the quotient (`compatible_quotient_iff`).

## The fixed Hodge target

Let $f:X\to\operatorname{Spec}\mathbb C$ be smooth of relative dimension
$d$, locally of finite type with $X$ Noetherian, and $p\in\mathbb N$.
Use the project's $E=\mathrm{hodgeClasses}(f,d,p)$ in rational Betti
$H^{2p}$, the degree $d-p$ rational Chow quotient $q$, and a specified
linear cycle map $\mathrm{cl}$ to that Betti group. Assume

1. $U=R\cap L^{-1}E$ is stable.
2. $B\le E\cap A$ and $E\le B+L(R)$.
3. The triples satisfy `OnProbesMod` for this $U$.

For any $x\in U$ with nonzero reading for every selected sign,
`GeometricHodge.at_iff_operator_sample` gives
$E\le A\iff\exists z,\ \mathrm{cl}(qz)=Lx$.
For the filtration reading $w$, `at_iff_corrected_operator_sample`
gives a section $r$ on $L(R)$ with the following equivalence for **every**
$x\in R$ with all residual signed readings nonzero.

$$
 \mathrm{GeometricHodge.At}(f,d,p,\mathrm{cl})
 \iff \exists z,\quad\mathrm{cl}(qz)=Lx-r(w(Lx)).
$$

The right side uses a raw rational cycle. The signed projection sends
$x$ to a full sample of $U$ realizing the corrected Betti input.
The choice of $r$ need not be canonical. No hypothesis of injectivity
of the cycle map or of $L$ is used.

## Quadric check and next geometric test

For the ruling comparison on $\mathbb P^1\times\mathbb P^1$ with
$K=\mathbb C$, $I=\mathrm{Bool}$ and $U=R$, both flips are negation.
Reversal is pushforward by the scheme factor exchange and pullback on
$H^2$. [QuadricAlgebraicActions](../../HodgeConjecture/Realization/Betti/QuadricAlgebraicActions.lean)
proves these squares on every matched representative. For the sample
$E_{01}$ use the vertical zero fiber $v$ and write $h=e_*v$.
[QuadricSampleCycles](../../HodgeConjecture/Realization/Betti/QuadricSampleCycles.lean)
recovers exactly $-(v+h)$ and $h-v$ as raw cycles (`sample_quadratic`,
`sample_cubic`). `covers_of_vertical` proves surjectivity for any linear
map from rational divisor Chow to $H^2$ with $[v]\mapsto LE_{01}$ and
the exchange law.

For a general comparison the smallest operator test is now to construct
a compatible triple for each generator and realize its errors
$P_{g,H}Lb-Lgb$ on the selected signed lines. Proving the errors zero
would additionally give the explicit reconstruction formulas. Neither
the operators nor the coverage and stability of $U$ follow just from
the split Chow algebra. The ambient geometric cycle class, its Hodge
comparison, and the corrected cycle still have to be supplied in general.

## Verification

From the repository root run
`LEAN_NUM_THREADS=1 make LAKE='lake --no-cache' check-toric-fixed`.
Lean 4.35.0 passed all 241 import checks, the 5,327-job build and
26 examples. [The declaration audit](../ToricFixedVerification.lean)
checked all 301 names, including 90 new declarations, against
`propext`, `Classical.choice` and `Quot.sound`. The examples include
the one-orientation obstruction, an empty label type, the geometric
factor swap, exact probe agreement on the quadric and divisor coverage.
