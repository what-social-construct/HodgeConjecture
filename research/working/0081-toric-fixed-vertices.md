# Fixed families and a signed Chow projector

Working note, 2026-12-25. Continuation of
[restricted variations](0080-restricted-variations.md) on
[d7bb5b9](https://github.com/what-social-construct/HodgeConjecture/commit/d7bb5b96ab00ded50047f6a269145e2462b90943).
The checked Lean declarations are in [1ea3df2](https://github.com/what-social-construct/HodgeConjecture/commit/1ea3df226b42d1fe1926e758ca89541a003928fa).

## What the flips fix

Write $T_I$ for the projective diagonal toric model over $\mathbf Q$,
$F_i$ for the sign change at label $i$, and $v_{ab}$ for the vertex
with $X_{ab}\ne0$ and $a\ne b$. The characters in the Lean statement
are homomorphisms from the character lattice to $\mathbf Q^\times$.
The actions are those of the corresponding rational torus points.

For any test scheme $Y$ (in Lean, `Scheme.{0}`) and $f:Y\to T_I$ landing in $X_{ab}\ne0$,

$$
 F_a f=f\quad\text{and}\quad F_b f=f
 \quad\Longleftrightarrow\quad f=v_{ab}\circ(\pi f),
$$

where $\pi:T_I\to\operatorname{Spec}\mathbf Q$ is the structure map.
Only decidable equality on $I$ is needed here. The identities are
equalities of scheme morphisms. The ratios $X_{ib}/X_{ab}$ for $i\ne a$
change sign under $F_a$ and $X_{aj}/X_{ab}$ for $j\ne b$ change sign
under $F_b$. Since 2 is invertible, their pullbacks vanish in global
sections. The relation $X_{ab}X_{ij}=X_{aj}X_{ib}$ determines every
other ratio. Generation by the entries and surjectivity of
dehomogenization give equality on the whole chart ring. This also
rules out infinitesimal motion.

For finite $I$ with at least two labels, fix $p:Y\to\operatorname{Spec}\mathbf Q$.
There is a bijection, compatible with precomposition in $Y$,

$$
 \{f:Y\to T_I\mid \pi f=p,\ F_i f=f\ \forall i\}
 \simeq \operatorname{LocConst}(Y,\{(a,b)\in I^2\mid a\ne b\}).
$$

The inverse glues $v_{ab}p$ along the clopen fibers of the label map.
The existing `supported_unique_of_all_flips` gives the unique supported
arrow at each point. The chart argument proves uniqueness on each
fiber as a morphism. This works for empty, disconnected and nonreduced
test schemes. On a connected scheme the map is a single vertex with a
unique ordered label. Fixedness under all flips is equivalent to
fixedness under every rational torus translation, since each vertex is
fixed by every translation and the flips are among the translations.
No smoothness hypothesis on $T_I$ is used.

The declarations in [ToricFixedVertex](../../HodgeConjecture/Realization/Chow/ToricFixedVertex.lean)
are in `ToricResidualExclusion`. The chart and connected statements are
`fixed_on_chart_iff_vertex` and `fixed_iff_unique_vertex`. The general
construction uses `FixedFamily`, `exists_unique_fixed_family`,
`exists_unique_vertex_labels`, `fixedFamilyEquiv`,
`fixedFamilyEquiv_supported` and `fixedFamilyEquiv_comp`.
The translation test is `fixed_iff_all_characters`.

## Which residual combinations can be selected?

Let $K$ be a field, $I$ a finite set with decidable equality, and $M$
the rational Chow correspondence algebra of the split $I$-scheme over
$K$. Write $R$ for the zero-diagonal subspace. For $i\ne j$ put

$$
 Q_{ij}=-(E_{ij}+E_{ji}),\qquad C_{ij}=E_{ji}-E_{ij}.
$$

Let $G$ be the set of these probes. On $M$, write $D_i$ for conjugation
by the label flip and $\tau$ for transpose. For $U\le R$ the following
conditions are equivalent.

1. $D_iU\subseteq U$ for every $i$, and $\tau U\subseteq U$.
2. $U=\operatorname{span}_{\mathbf Q}(G\cap U)$.
3. The signed projector $P_U$ below has range $U$.

Indeed $(1-D_i)(1-D_j)x$ is four times the part supported on the
two orientations of the pair. Adding and subtracting its transpose
isolates each sign. Conversely every probe is an eigenvector of every
flip and of transpose. Stability of $U$ suffices, without an action
on the target of the comparison.

Put $[z]_U=z$ when $z\in U$ and $[z]_U=0$ otherwise. Define $P_U$ on
the diagonal to be zero and extend the following rule linearly.

$$
 P_U E_{ij}=-\tfrac12([Q_{ij}]_U+[C_{ij}]_U).
$$

The test $[\,\cdot\,]_U$ is used only on these probes. For arbitrary $U$
the linear operator is idempotent with range $\operatorname{span}(G\cap U)$.
It can miss part of $U$. For example $U=\mathbf Q E_{01}$ is not stable
under transpose. An empty residual presents no problem for the projector.

For the split scheme of **ordered pairs**, the usual action by pullback,
intersection and pushforward gives an algebra equivalence from its
correspondence algebra to $\operatorname{End}_{\mathbf Q}(M)$. This follows by
identifying its action with matrix multiplication. Thus $P_U$ has a
unique representing convolution idempotent $c_U$ on that scheme. The
construction uses classical membership in $U$. It supplies no decision
procedure for Hodge type.

All three files use `SplitResidualProbes`.

- [ToricStableResidual](../../HodgeConjecture/Realization/Chow/ToricStableResidual.lean)
  proves `stable_eq_span` and `vanishes_on_stable_iff`.
- [ToricSignedProjector](../../HodgeConjecture/Realization/Chow/ToricSignedProjector.lean)
  defines `selectedProbe` and `signedProjection` and proves the
  `signedProjection_diagonal`, `signedProjection_edge`,
  `signedProjection_quadratic`, `signedProjection_cubic`,
  `range_signedProjection` and `signedProjection_idempotent` formulas.
- [ToricSignedCorrespondence](../../HodgeConjecture/Realization/Chow/ToricSignedCorrespondence.lean)
  gives `pairActionEquiv`, `pairActionEquiv_apply`, `signedCorrespondence`,
  `signedCorrespondence_idempotent`, `action_signedCorrespondence`,
  `Stable`, `generator_flip`, `generator_reverse`,
  `range_signedProjection_iff` and `exists_action_iff`.

## The comparison square

The following results are in [ToricFixedHodge](../../HodgeConjecture/Realization/ToricFixedHodge.lean).
For linear maps $M\xrightarrow{L}H\xrightarrow{w}W$ over a field and
$R\le M$, suppose $P^2=P$ and $\operatorname{im}P=R\cap L^{-1}\ker w$.
Then `RestrictedVariations.exists_compatible_section` gives a linear
$r:W\to H$ satisfying

$$
 r(wD)\subseteq D,\qquad wrw|_D=w|_D,\qquad
 (1-rw)Lx=L(Px)\quad(x\in R),\qquad D=L(R).
$$

Choose a section $s$ of $wL$ on its readings from $R$ and take
$r=L(1-P)s$. For $x\in R$, the difference $x-s(wLx)$ belongs to the
range of $P$ and is therefore fixed by $P$. This proves the square
even when $L$ is not injective. It establishes existence of a compatible
section, with no assertion about an arbitrary previously chosen section.

In the application $K$ and $I$ are in `Type`. Take $f:X\to\operatorname{Spec}\mathbf C$ smooth of
relative dimension $d$, $p\in\mathbf N$, $H=H^{2p}_B(X,\mathbf Q)$,
$E=$ `GeometricHodge.hodgeClasses f d p` and $w=$ `filtrationReading f d p`.
The map $L:M\to H$ is rational linear. Set $U=R\cap L^{-1}E$.
Assume `Stable K U`. Then `GeometricHodge.signed_projector_image` and
`signed_correction_square` give

$$
 L(\operatorname{im}P_U)=L(R)\cap E,\qquad
 (1-rw)Lx=L((c_U)_* x)\quad(x\in R)
$$

for a section as above. Neither result needs a proposed cycle map on $X$.

## Exactly what a counterexample would require

For the cycle statements also assume `IsNoetherian X` and
`LocallyOfFiniteType f`. Supply a rational linear map
$\mathrm{cl}:CH_{d-p}(X)_{\mathbf Q}\to H$. Put
$A=\operatorname{im}\mathrm{cl}$ and let $q$ be $L$ followed by $H\to H/A$.
In addition to stability, assume $B\subseteq A\cap E$ and $E\subseteq B+L(R)$.
Then `GeometricHodge.at_iff_signed_correspondence` and
`at_iff_signed_probes` give

$$
 \mathrm{At}(f,d,p,\mathrm{cl})
 \iff \forall y\in M\ \exists z,\ \mathrm{cl}(z)=L(P_U y)
 \iff \forall x\in G,\ Lx\in E\Rightarrow q(x)=0.
$$

For the toric implication use the original `ToricResidualExclusion.Support`
on a connected parameter scheme $Y$. It assigns $s_a:Y\to T_I$ to
each nonzero quotient class $a$, with $s_{-a}=s_a$ and
$F_i s_{q(x)}=s_{q(D_i x)}$ for $x\in R$ when both sides are defined.
Write $Z_x=\overline{s_{q(x)}(Y)}$ and $\tau_T$ for toric transpose.

For any signed probe with $q(x)\ne0$, `generator_fixed`,
`generator_vertex` and `generator_separated` give a fixed map, a unique
ordered vertex, and
$Z_{\tau x}\cap\tau_T(Z_x)=\varnothing$. These conclusions use the
support laws and the signed probe alone. They require neither Hodge
type nor coverage. The vertex need not have the labels of the probe.

Under the comparison hypotheses, `GeometricHodge.counterexample_forces_signed_vertex`
produces such a probe with $Lx\in E$ from any failure of `At`.
Consequently `at_of_signed_intersections` only asks for intersection
when $x\in G$, $Lx\in E$ and both $q(x)$ and $q(\tau x)$ survive.
The source may be reducible. The original support assignment suffices
because no correction changes the selected probes.

**Logical cost.** The intersection condition is automatic if `At` holds,
since there are then no surviving signed Hodge probes. It is therefore
equivalent to `At` with these hypotheses. Flip equivariance and sign
independence alone allow a constant vertex. An independent geometric
argument is still needed.

For another variety one must construct the comparison and coverage,
verify stability of $U$, and supply either actual lifts on $X$ or
geometric support with a reason for intersection. A focused next
target is transport under factor exchange just on the selected lines.
For example, $s_{q(\tau x)}\circ d_x=\tau_T\circ s_{q(x)}$ for some
$d_x:Y\to Y$ already gives an intersection by evaluating at one point.
This argument uses the original model even in the presence of the
[four-label smoothness obstruction](../TORIC_RESIDUES.md). The
correspondence on the split scheme alone gives no correspondence on $X$.

## Verification

The [focused suite](../ToricFixedVerification.lean) checks the two
endpoint equations for three labels, the one-label empty residual,
failure to recover a line with one orientation, and the constant
support assignment. Two quadric checks use the **specialization**
kernel. Write $L$ for the existing ruling comparison. For
$U=R\cap L^{-1}\ker(\mathrm{specialize})$ the suite proves
$\operatorname{im}P_U=U$ and
$P_U E_{01}=-C_{01}/2$. It uses `QuadricResidualTransport.alternating_source`
and `QuadricRulingTransport.cubic_specialization` and
`quadratic_specialization`. It makes no identification of this kernel
with the Hodge subspace.

Run from the repository root.

```sh
LEAN_NUM_THREADS=1 make LAKE='lake --no-cache' check-toric-fixed
```

Lean 4.35.0 built all five modules in the 4,963-job build. The six
examples passed and the suite checked all 39 public declarations above
against `propext`, `Classical.choice` and `Quot.sound`. All 219 import
checks passed. The independent Hodge statement does not import this
argument. The signed Chow construction does not import the Hodge
statement, Betti theory or de Rham theory.
