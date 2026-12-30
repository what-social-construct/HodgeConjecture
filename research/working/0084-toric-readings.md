# What the toric symmetries detect

Working note, 2026-12-27. The base is
[950fc10](https://github.com/what-social-construct/HodgeConjecture/commit/950fc107d8fd5012e984c0d15865584c66bfad0f).
These results and the preceding [alternating lift](0083-alternating-lift.md)
are at [0e1142f](https://github.com/what-social-construct/HodgeConjecture/commit/0e1142f8afe843ef45cd169d4316eef94b73dd25).

Two different stability questions arise for a comparison $L$.

* Does the symmetry act on the realized subspace? The exact test is
  stability of the kernel there.
* Can we prove algebraicity by testing one class? Stability of the
  algebraic preimage suffices. This criterion works independently of
  descent through the kernel.

On the smooth quadric we can identify the resulting linear operators
with geometric ones. The alternating coordinate is a normalized
restriction to the conjugation graph. The other coordinate detects
survival under specialization.

## Extracting the two signs

Work over a field $K$ with finite label type $I$ and decidable equality
in the same universe. Use the rational split Chow algebra $M$ and its
zero-diagonal subspace $R$. Write $x_{ij}$ for row $i$, column $j$ of
the matrix of $x$. The ordered edge $E_{ij}$ occupies row $j$, column
$i$. For $i\ne j$ put

$$
 C_{ij}=E_{ji}-E_{ij},\quad Q_{ij}=-(E_{ij}+E_{ji}),\qquad
 a_{ij}(x)=\frac{x_{ij}-x_{ji}}2,\quad
 s_{ij}(x)=-\frac{x_{ij}+x_{ji}}2.
$$

Let $F_i$ be conjugation by the single-label sign change and $\sigma$
factor exchange. For $y_{ij}=(1-F_i)(1-F_j)x$ the
[extraction identities](../../HodgeConjecture/Realization/Chow/ToricPairReading.lean)
are

$$
 y_{ij}-\sigma y_{ij}=8a_{ij}(x)C_{ij},\qquad
 y_{ij}+\sigma y_{ij}=8s_{ij}(x)Q_{ij}.
$$

These hold on all $M$. The alternating readings vanish together exactly
when $\sigma x=x$. On $R$ the symmetric readings vanish together exactly
when $\sigma x=-x$. In a subspace stable under the flips and reversal,
a single nonzero coefficient forces membership of its corresponding
signed line. The Lean declarations in `SplitResidualProbes` are
`extract_cubic`, `extract_quadratic`, `pairReading_zero_iff`,
`symmetricReading_zero_iff`, `cubic_mem_of_pairReading` and
`quadratic_mem_of_symmetricReading`.

## Descent to the Betti image

Take any rational linear $L:M\to H$ and stable $U\le R$. Write
$D=L(U)$, $N=U\cap\ker L$. In
[ToricDetection](../../HodgeConjecture/Realization/Chow/ToricReadingDescent.lean),
`stable_kernel_iff` says $N$ is stable exactly when there are linear
endomorphisms $\widehat F_i,T$ of $H$ satisfying

$$
 \widehat F_i Lx=LF_i x,\qquad TLx=L\sigma x\qquad(x\in U).
$$

Assume this kernel condition. Let $P_N$ be the
[signed selector](0081-toric-fixed-vertices.md). The following formulas
determine the recovery map $r$ on $D$, exchange $T$ and the vector
reading $w$.

$$
 r(Lx)=x-P_Nx\quad (x\in U),\qquad T=L\sigma r,\qquad
 w(h)_{ij}=a_{ij}(r(h)).
$$

The extension outside $D$ uses a choice. On $D$, $Lr=1$, $T^2=1$ and

$$
 w(h)=0\quad\Longleftrightarrow\quad Th=h.
$$

Thus the [detection requirement](0083-alternating-lift.md#an-exact-test-on-the-target)
holds on $D$. For $i\ne j$, $w(Lx)_{ij}$ is $a_{ij}(x)$ if
$LC_{ij}\ne0$ and zero otherwise. For a selected cubic $C_{ij}\in U$,
the original coefficient factors linearly through $L|_U$ exactly when
$LC_{ij}\ne0$. See `recover_apply`, `recover_section`, `exchange_apply`,
`exchange_twice`, `readings_zero_iff`, `readings_of_ne_zero`,
`readings_of_zero` and `coefficient_descends_iff`.

## A single input independent of the comparison

Call $x$ a full sample for $U$ if each signed line in $U$ has nonzero
corresponding coefficient on $x$. The
[sample results](../../HodgeConjecture/Realization/Chow/ToricSignedSample.lean)
use finite avoidance of proper subspaces over $\mathbf Q$. There is
such an $x$ in $U$, including when no line is selected. More strongly,
choose $x_0\in R$ once with every signed coefficient nonzero. For each
$U\le R$, the projected sample $P_Ux_0$ retains every required nonzero
coefficient. See `exists_fullSample` and `fullSample_signedProjection`.

For stable $U\le R$ and stable $V\le M$, containment $U\le V$ is
equivalent to $U\cap V$ containing a full sample for $U$
(`le_iff_fullSample`). Indeed, the two extraction identities recover all
selected signed lines inside $V$, and those lines span $U$.

## The Hodge target

Use the [fixed target](0081-toric-fixed-vertices.md#the-comparison-square)
with $K,I$ in `Type`, $f:X\to\operatorname{Spec}\mathbf C$ smooth of
relative dimension $d$, $X$ Noetherian and $f$ locally of finite type.
For $p\in\mathbf N$ let $H$ be rational Betti cohomology of degree $2p$,
$E$ the specified Hodge subspace and $A=\operatorname{im}\mathrm{cl}$
for a proposed map from $CH_{d-p}(X)_{\mathbf Q}$ to $H$. Take
$U=R\cap L^{-1}E$ stable and suppose $B\le A\cap E$, $E\le B+L(R)$.

[The four reductions](../../HodgeConjecture/Realization/ToricReadingHodge.lean)
are in `GeometricHodge`.

* `at_iff_toric_readings` assumes $N$ stable. Then $E\le A$ exactly
  when each selected quadratic has algebraic image and each selected
  cubic $C$ has $w(LC)=w(\mathrm{cl}\,a)$ for some Chow classes $a,b$
  with $\mathrm{cl}\,a\in D$ and $\mathrm{cl}\,b=T(\mathrm{cl}\,a)$.
* `at_iff_fullSample` assumes $V=U\cap L^{-1}A$ stable. For every
  full sample $x\in U$, $E\le A$ exactly when $Lx\in A$.
* `exists_uniform_toric_test` makes the order of choices explicit.
  Choose $x_0$ in $R$ before $L$. For each $L$ with stable $U$ choose
  a compatible section $s$ of the filtration reading $q$ on $L(R)$.
  For every subsequent choice of cycle map and $B$ with the stated
  coverage and stable $V$,

$$
 E\le A\quad\Longleftrightarrow\quad (1-sq)Lx_0\in A,\qquad
 (1-sq)Lx_0=L(P_Ux_0).
$$

* `at_iff_sample_differences` requires neither $N$ nor $V$ stable.
  Given a full sample $x\in U$, $E\le A$ exactly when $Ly_{ij}$ and
  $L\sigma y_{ij}$ both belong to $A$ for all $i\ne j$.

The [regressions](../ToricFixedVerification.lean) check the empty
label case and two failures on two labels. Taking a single ordered
matrix entry for $L$ preserves a nonzero cubic but prevents its
coefficient from descending. Also $E_{01}$ alone has both readings
nonzero, yet its span omits $E_{10}$. That span fails reversal stability.

## Identifying both graph tests on the quadric

[QuadricPairReadings](../../HodgeConjecture/Realization/Betti/QuadricPairReadings.lean)
uses the two-label ruling comparison with $U=R$. It is bijective there,
so the restricted kernel is zero. On the entire $H^2$ of the smooth
quadric, `exchange_eq` and `descended_reading` identify $T$ with factor
exchange and $w_{01}$ with $-1/2$ times the conjugation-graph reading.
On any split input $x$, even one with diagonal terms,

$$
 \mathrm{test}_{\mathrm{conj}}(Lx)=-2a_{01}(x),\qquad
 \mathrm{test}_{\mathrm{id}}(Lx)=-2s_{01}(x).
$$

The two readings determine the Betti image. Exchange fixes it exactly
when $a_{01}(x)=0$, while specialization kills it exactly when
$s_{01}(x)=0$. The raw representative of the alternating component is
$a_{01}(x)$ times the horizontal zero fiber minus the same multiple
of the vertical one. See `betti_eq_iff`, `fixed_iff`, `specialize_iff`
and `representative_eq`.

## Remaining geometry

On general $X$, the descended maps are linear operations on $L(U)$.
The construction alone gives no geometric action on $X$ and produces
no Chow representative on $X$. It still needs a comparison with
coverage and stable $U$ as well as the underlying cycle map and Hodge
comparison. For the single-sample route, a useful next lemma for a
proposed comparison would show that whenever $z\in U$ and $Lz$ is
algebraic, $LF_i z$ and $L\sigma z$ are algebraic. This is precisely
the stability of $V$. One must then construct the representative of
the corrected sample. For the reading route one needs a stable kernel
and matching Chow pairs, as well as the quadratic comparison.

## Verification

From the repository root run
`LEAN_NUM_THREADS=1 make LAKE='lake --no-cache' check-toric-fixed`.
Lean 4.35.0 passed all 233 import checks, the 5,314-job build and
21 examples. [The audit](../ToricFixedVerification.lean) checked 211
named declarations against `propext`, `Classical.choice` and `Quot.sound`.
The 54 additions comprise 53 declarations in the new modules and the
existing `SplitResidualProbes.double_difference`, now public for reuse.
