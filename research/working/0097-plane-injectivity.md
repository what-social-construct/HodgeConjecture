# Injectivity on the plane by scaling in one extra coordinate

Working note, 2026-12-30. This continues the
[combined fixed locus calculation](0096-twisted-quotient.md).
The last pushed Lean and manuscript checkpoints are
`a97dfa1048da1275a05a3bec2587ad342072e7aa` and
`067a7ae011729dcb4529887e7d683a220806c675`.

## Result

Let $P=\mathbf A^2_{\mathbf C}$, $W=\mathbf A^3_{\mathbf C}$ and
$X=\mathbf P^1_{\mathbf C}\times_{\mathbf C}\mathbf P^1_{\mathbf C}$.
Fix a prime $\ell$, including $\ell=2$, and write
$B^i_n(Y)=H^i(Y_{\mathrm{ét}},\mu_{\ell^n})$ for ordinary cohomology
on the small étale site. **For $i>0$, countability of $B^i_1(W)$
implies $B^i_n(P)=0$ for every $n\ge 0$.** In particular, at $i=2$
every homomorphism
$$
 f:B^2_1(P)\longrightarrow H^2_{\rm sing}(\mathbf C^2,\mathbf Z/\ell)
$$
is injective under that single countability hypothesis.

**On paper** the hypothesis follows from
[Milne, Lectures on Étale Cohomology, Theorem 19.1(b), p. 123](https://www.jmilne.org/math/CourseNotes/LEC.pdf#page=123).
The base $\mathbf C$ is separably closed of characteristic zero and
$\mu_\ell$ is finite locally constant on $W$, hence constructible with
order invertible on the base. The theorem gives finiteness of ordinary
cohomology even though $W$ is affine. This proves the injection without
invoking comparison on either $P$ or $X$.

**In Lean** the implication is checked. The remaining sufficient input
for degree two is

```lean
Countable (EtaleTate.smallH ℓ 2 AffinePlaneContraction.space 1)
```

There is no formal proof of this input in this calculation. The finite
coefficient sheaf alone gives no such bound on the group. The earlier
`SingularAb.planeH2_subsingleton` proves the target zero. Thus the zero
homomorphism `planeComparison` is the unique possible map on these
groups. This identifies the map in this degree without constructing
a comparison functor or a comparison on a general variety.

## Separation by a slice

For $t\in\mathbf C$ use the polynomial morphism
$F_t(x,y,z)=((z-t)x,(z-t)y)$ from $W$ to $P$. For $s\ne t$ set
$$
 I_{s,t}(u,v)=\left(\frac{u}{t-s},\frac{v}{t-s},t\right).
$$
Then $F_s I_{s,t}=\mathrm{id}_P$ and $F_t I_{s,t}$ factors through
the origin. The two equalities are checked on polynomial rings in
[AffinePlaneContraction](../../HodgeConjecture/Geometry/AffinePlaneContraction.lean).
The existing `planeIso` identifies this polynomial plane with the
product of the two affine charts in the ruling calculation.

In positive degree the constant map acts by zero since
$\operatorname{Spec}\mathbf C$ has zero higher étale cohomology.
For $a,b\in B^i_n(P)$ the two slice identities give
$$
 F_s^*a=F_t^*b \quad\Longleftrightarrow\quad a=b=0
 \qquad (s\ne t).
$$
Indeed restriction along $I_{s,t}$ gives $a=0$ and restriction along
$I_{t,s}$ gives $b=0$. Thus a single nonzero $a$ would embed the set
$\mathbf C$ into $B^i_n(W)$ by $t\mapsto F_t^*a$. Countability even
of this individual range rules it out. At level one this proves the
claim for $\mu_\ell$. Exactness for successive roots of unity propagates
the bound of one element to every level by `EtaleTate.smallH_bound`.

## Checked interfaces

The following names are in `HodgeConjecture.EtaleRuling`.
[PlaneScaling](../../HodgeConjecture/Realization/Etale/PlaneScaling.lean)
uses `smallPull` transported along `EtaleTate.stageEquiv` and checks
composition and identity. For $i=d+1$ and natural $d,n$ it proves

| Declaration | Statement |
|---|---|
| `slicePull_left`, `slicePull_right` | $I_{s,t}^*F_s^*=\mathrm{id}$ for $s\ne t$ and $I_{s,t}^*F_t^*=0$. The left identity holds also in degree zero. |
| `scalePull_eq_iff`, `scaleFamily_injective` | The two images for distinct parameters intersect only at zero. A nonzero class separates all parameters. |
| `scaleRange_countable_iff` | $\{F_t^*a:t\in\mathbf C\}$ is countable iff $a=0$. |
| `plane_subsingleton_of_countable`, `plane_all_levels_of_countable` | Countability on $W$ at level $n$, or just at level one, gives $B^i_n(P)=0$. |

[PlaneInjection](../../HodgeConjecture/Realization/Etale/PlaneInjection.lean)
specializes to $i=2$. For any $f$ as above, `planeComparison_unique`
gives $f=\mathrm{planeComparison}(\ell)$. The two exact criteria are

$$
\begin{aligned}
 f\text{ injective}
 &\Longleftrightarrow \forall a\in B^2_1(P),\
     \exists s\ne t,\ F_s^*a=F_t^*a\\
 &\Longleftrightarrow H^2(P_{\mathrm{ét}},\mathbf G_m)[\ell]=0 .
\end{aligned}
$$

These are `planeComparison_injective_iff_collision` and
`planeComparison_injective_iff_torsion_free`. The latter uses the
Kummer sequence and `plane_units_first`, the vanishing of the Picard
group of the factorial affine plane. A repeated pullback for each
class is the smallest condition used by the slice argument. The
hypothesis allows the pair to depend on the class. Countability of the
entire three-space group is a sufficient input.

```lean
variable (ℓ : ℕ) [Fact ℓ.Prime]
variable (f : smallH ℓ 2 plane 1 →+ SingularAb.planeH2 ℓ)

example (h : Countable (smallH ℓ 2 space 1)) : Function.Injective f :=
  planeComparison_injective_of_countable ℓ f h

example (h : Finite (smallH ℓ 2 space 1)) : Function.Injective (planeComparison ℓ) :=
  planeComparison_injective_of_finite ℓ h
```

Here `plane` is `EtaleRuling.plane` and `space` is
`AffinePlaneContraction.space`. From the same degree-two countability
input the following results hold.

* `rationalCorner_of_space_countable` excludes the compatible
  obstruction of note 0096. By `kernel_iff_rationalCorner` the full
  rational diagonal kernel is the signed ruling line.
* `twisted_line_of_space_countable` gives a unique $c\in\mathbf Q_\ell$
  with $x=c(\sqrt{\ell}\otimes v)$ for each $x$ fixed by conjugation
  combined with exchange in the extended kernel.
* `primeBound_of_space_countable` gives finiteness and
  $\#B^2_1(X)\le\ell^2$. Then `kummerPair_bijective_of_space_countable`
  shows that the two Kummer ruling coordinates give a bijection
  $(\mathbf Z/\ell^n)^2\to B^2_n(X)$ for every $n$, using `stageEquiv`
  to identify the tower group with the small-site group.

These conclusions concern the split quadric. They leave the étale
specialization to the cone and the general Hodge target open.

## Verification

The Lean declarations and regression checks are at
`8f905bf729337a3e8a557133d259c67141f48c46`.

Run `LEAN_NUM_THREADS=1 make LAKE='lake --no-cache' check-plane-injection`
from the repository root. The [focused audit](../PlaneInjectionVerification.lean)
checks the hypotheses and transitive proof dependencies.

On 2026-12-30 the Lean 4.35.0 target passed 354 layer checks, a
4,252-job build, 12 examples, 31 public declaration checks and five
proof-dependency checks. The allowed axioms were `propext`,
`Classical.choice` and `Quot.sound`. The countability proof of
injectivity and the all-level vanishing theorem both use the two
scheme identities and étale point vanishing. Neither depends on
`SingularAb.planeH2_subsingleton`. The signed-line proof does use
the singular group calculation, with no dependence on
`EtaleLine.LineBound`, `QuadricEtale.QuadricBound`,
`QuadricEtale.PrimeQuadricBound` or `QuadricEtale.SmallQuadricBound`.
The separate proof of bijectivity derives the surface bound before
applying the earlier Kummer calculation.
