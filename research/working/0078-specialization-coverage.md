# Coverage from common pullbacks

Working note, 2026-12-24. Continuation of [residual transport](0077-residual-transport.md)
on [d7bb5b9](https://github.com/what-social-construct/HodgeConjecture/commit/d7bb5b96ab00ded50047f6a269145e2462b90943).
The checked Lean declarations are in [1ea3df2](https://github.com/what-social-construct/HodgeConjecture/commit/1ea3df226b42d1fe1926e758ca89541a003928fa).
We can test the coverage hypothesis independently of lifting the vanishing
classes. On the smooth quadric a single known algebraic class suffices.

## The general test

Let $V$ be a vector space over a field, $B,E\subseteq V$ subspaces, and
$s_i:V\to W_i$ linear maps. Think of $B$ as a supply of known algebraic
classes fixed before attempting to cover the target $E$. For the algebraic
dual, write $B^\perp=\{\phi\in V^*:\phi(B)=0\}$. Then

$$
E\subseteq B+\sum_i\ker s_i
\quad\Longleftrightarrow\quad
B^\perp\cap\bigcap_i\operatorname{im}(s_i^*)\subseteq E^\perp.
$$

A functional on $V$ detects a failure of coverage precisely when it kills
$B$, factors through every $s_i$, and is nonzero somewhere on $E$.
The functional is the same for all $i$. Its factorizations may differ.
There is no finite-dimensionality or finiteness assumption. For one map
$s$ the test is just $s(E)\subseteq s(B)$.

The [linear proofs](../../HodgeConjecture/LinearAlgebra/SpecializationCoverage.lean)
are `cover_iff_map_le`, `cover_iff_dual` and `cover_iff_common_descent` in
`SpecializationCoverage`. If $s_iT_i=s_i$, every common functional is fixed
by all $T_i^*$. Thus it suffices to test all such fixed functionals
(`cover_of_invariant_tests`). This implication needs no finite group or
averaging. Equality of the two sets of tests would require more input.

In rational singular homology take continuous $f_i:X\to Y_i$ and
$s_i=(f_i)_*$ in degree $n$. Naturality of the evaluation pairing
identifies the dual images above with the pullback images
$f_i^*H^n(Y_i,\mathbf Q)$. The [singular comparison](../../HodgeConjecture/Realization/Betti/SpecializationCoverage.lean)
proves `SingularSpecialization.descends_iff`, `cover_iff_pullbacks` and
`cover_iff_pullback`. This uses the project's actual singular chain and
cochain comparison.

At the independently defined Hodge target, let $c$ be the proposed cycle
map. [`GeometricHodge.at_of_invariant_tests`](../../HodgeConjecture/Realization/GeometricHodgeBridge.lean)
requires $B\subseteq\operatorname{im}c$, $s_iT_i=s_i$, the fixed functional
test above, and $\ker s_i\subseteq\operatorname{im}c$ for each $i$.
Together they imply `GeometricHodge.At`. This uses forward coverage only.

## One degeneration of the smooth quadric

Let $X=\mathbf P^1_{\mathbf C}\times\mathbf P^1_{\mathbf C}$ and let $H,V$
denote the horizontal and vertical ruling classes on the two coordinate
zero fibers. Put $h=c(H)+c(V)$ and $b=[H]+[V]$ in cohomology and homology,
respectively. The cone contraction $q$ induces $\mathrm{sp}=q_*$ in degree
two. Its shrinking sphere is the graph of conjugation $\Gamma$.

The pullback image from the cone is the kernel of the graph test
$t_\Gamma$ by `QuadricSpecialization.cone_image`. On one affine chart the
second ruling generates $H^2$ and the first restricts to zero. For a
descending $z$, subtract $a h$ to kill the chart restriction. The
Mayer–Vietoris overlap leaves at most a multiple of the first ruling.
The first ruling has graph test $1$, whereas $t_\Gamma(h)=0$. Hence the remainder is
zero. This is [`QuadricResidualSupport.graph_kernel_span`](../../HodgeConjecture/Realization/Betti/QuadricResidualSupport.lean).

Since $\langle h,b\rangle=2$, a descending class pairing trivially with $b$
vanishes. The dual criterion now proves

$$
H_2(X,\mathbf Q)=\mathbf Q b\oplus\ker\mathrm{sp}.
$$

The intersection is zero because $h$ descends and pairs nontrivially with
$b$. See [`QuadricCoverage`](../../HodgeConjecture/Realization/Betti/QuadricCoverage.lean)
for `sum_pairing`, `cone_detected`, `homology_cover` and `homology_split`.

On cohomology let $Q=(1-\tau^*)/2$ for factor exchange $\tau$. For every
$z$, the class $z-Qz$ has graph test zero, hence belongs to $\mathbf Q h$.
The diagonal test kills $Qz$ and takes $h$ to $2$. Therefore

$$
H^2(X,\mathbf Q)=\mathbf Q h\oplus\operatorname{im}Q .
$$

Here `remainder` and `betti_split` give the decomposition, `sum_algebraic`
lifts the known line and `signed_outside` proves it is proper. The earlier
projected lift `QuadricResidualProbe.chow` supplies the remaining line,
giving `algebraic`. The proof of `specialization_cover` uses the established
ruling identification $r:H^2(X)\simeq H_2(X)$ to replace the sign image
with $\ker(\mathrm{sp}\circ r)$.

## The fixed target

[`QuadricHodgeTarget`](../../HodgeConjecture/Realization/QuadricHodgeTarget.lean)
uses smoothness of the projective line, base change and composition to
prove `product_smooth` in relative dimension two. For the singleton
family $s=\mathrm{sp}\circ r$ and $T=\tau^*$, `specialize_swap` proves
$sT=s$. If $\phi T=\phi$, then $\phi Q=0$. By `remainder` the value of
$\phi$ on $h$ therefore determines it everywhere (`invariant_detected`).
The application of `at_of_invariant_tests` in `target` is

```lean
GeometricHodge.At (projectiveLineProductStructureMorphism ℂ) 2 1
  ordinaryChowCycleClass
```

This is the fixed codimension-one implication for the product realization.
The proof actually covers the entire rational degree-two group, so it
does not compute the holomorphic filtration. The map uses the established
presentation of the rational Chow quotient by the two fibers. The
identification between degree-two cohomology and homology via the rulings
is specific to this example.

## Scope and next test

The useful test on a new variety is to compute the common pullback
subspace independently of the putative cycle map. For instance, if that
subspace has a finite spanning family, it suffices to exhibit known
algebraic classes whose evaluations distinguish its elements. The linear
criterion also allows a remaining kernel of evaluations if every such
functional already annihilates the Hodge target.

This leaves two separate geometric obligations. One must construct the
family and prove that detection statement. One must also lift the
relevant vanishing classes. With the current sufficient criterion the
lifts cover the full kernels. On a family with non-Hodge vanishing
directions the [restricted test](0077-residual-transport.md#both-inclusions-from-a-cover)
is more appropriate. No family or lift theorem for arbitrary smooth
projective varieties is asserted.

## Verification

The [quadric suite](../QuadricSpecializationVerification.lean) runs via
`LEAN_NUM_THREADS=1 make LAKE='lake --no-cache' check-quadric-specialization`.
The [geometric suite](../GeometricHodgeVerification.lean) uses the existing
[geometric target checks](../TARGET_BRIDGE.md#verification). Both use the
axiom allowlist `propext`, `Classical.choice`, `Quot.sound`.

The local Lean 4.35.0 run passed 211 layer checks, the 4,949-job build,
18 quadric examples, 598 named quadric axiom checks and five transitive
proof checks. The geometric suite passed nine examples and 120 named
axiom checks. This step adds 23 public declarations across the two suites.

The proof checks on `homology_split` and `algebraic` require the chart
calculation and exclude the listed global spanning results, the ruling
identification and the earlier global injectivity and surjectivity
theorems for the cycle map. These checks concern the proofs of the two
intermediate results. The fixed-target application uses the established
ruling identification for specialization, and the chart calculation still
uses the cohomology of a chart and the overlap.
