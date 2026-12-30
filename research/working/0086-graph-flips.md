# A non-scalar label flip on the quadric

Working note, 2026-12-27. Graph flips at [0e1142f](https://github.com/what-social-construct/HodgeConjecture/commit/0e1142f8afe843ef45cd169d4316eef94b73dd25). Follow-up to
[algebraic stability](0085-algebraic-stability.md) on base
[950fc10](https://github.com/what-social-construct/HodgeConjecture/commit/950fc107d8fd5012e984c0d15865584c66bfad0f).

The subsequent [generic-fiber calculation](0087-generic-fiber.md) settles the projection-degree test left open in this note.

On $X=\mathbb P^1_{\mathbb C}\times\mathbb P^1_{\mathbb C}$, the
retraction $r(x,y)=(x,0)$ gives an explicit sign change
$1-2r^*$ on $H^2(X,\mathbb Q)$. The two ruling classes have opposite
signs. With three labels, this operator intertwines a genuine endpoint
flip on split Chow pairs. This example uses a chosen comparison with
two symmetric coordinates. The original two-label ruling comparison
still realizes reversal by scheme factor exchange.

Two rational-equivalence questions enter the construction. The
operator on $X$ descends to divisor Chow. Its description using
$\Delta-2\Gamma_r$ as an actual cycle on $X\times X$ is also checked.
Dependence only on the **Chow class of the correspondence** requires
a further result on the product. The last section isolates one
sufficient principal-divisor identity.

## The split source and the limit of reversal

For a field $K$ and a finite label type $I$ with decidable equality
in the same universe, let $M$ be the rational split Chow algebra and
$R$ its zero-diagonal part. Write $F_t$ for conjugation by the sign
change at $t$, and $\sigma$ for transpose. In
[ToricIncidenceFlip](../../HodgeConjecture/Realization/Chow/ToricIncidenceFlip.lean),
`ToricTransport.incidenceProjector` is diagonal pushforward from the
pair scheme of the intersection square of the difference probe at $t$.
Its action keeps exactly the entries with one endpoint at $t$.
Consequently $1-2P_t$ realizes $F_t$, squares to one and commutes
with reversal. See `incidence_entries`, `incidenceProjector_idempotent`,
`action_flipCorrespondence` and `flipMap_reverse`.

For $i\ne j$ the two probes $Q_{ij}=-(E_{ij}+E_{ji})$ and
$C_{ij}=E_{ji}-E_{ij}$ have the same endpoint weight
$\epsilon_{ij}(t)=-1$ for $t\in\{i,j\}$ and $+1$ otherwise.
For pairwise distinct $i,j,k$, suppose $Q_{ij},Q_{jk}\in U\le M$
and both survive a rational linear map $L:M\to H$. Then
`flip_not_in_exchange_span` proves

$$
 \nexists a,b\in\mathbb Q,\quad
 \forall x\in U,\qquad LF_i x=aLx+bL\sigma x.
$$

Both probes are fixed by reversal. Their $i$-weights are opposite.
This test also works with $L$ replaced by its composite with a quotient,
provided both images there remain nonzero.

## The geometric operator and a comparison

[QuadricRetraction](../../HodgeConjecture/Realization/Betti/QuadricRetraction.lean)
proves $r^2=r$. On Betti cohomology the scheme pullback $P=r^*$
fixes the first ruling class $v$ and kills the second $h$
(`betti_first`, `betti_second`). On rational divisor Chow, project
$(a,b)\mapsto(a,0)$ in the proved fiber basis. On raw rational cycles,
take the quotient and lift the first coordinate using the chosen
vertical zero fiber. The latter depends on the representative choice.
`class_raw` and `realize_chow` prove both commutative squares.
`projector_idempotent` and `flip_sq` hold on all three spaces.

[QuadricIncidenceComparison](../../HodgeConjecture/Realization/QuadricIncidenceComparison.lean)
chooses, over $K=\mathbb C$, for pairwise distinct $i,j,k$,

$$
 Lx=s_{ij}(x)v+s_{jk}(x)h,\qquad
 s_{ij}(x)=-\frac{x_{ij}+x_{ji}}2,\qquad
 W(a,b)=b\,1+(a-b)P .
$$

`images` sends $Q_{ij},Q_{jk}$ to $v,h$ respectively. `covers` gives
$L(R)=H^2(X,\mathbb Q)$. `representative` realizes every input using
the same two zero fibers. `intertwines` and `reversal` prove on all $M$

$$
 LF_t x=W(\epsilon_{ij}(t),\epsilon_{jk}(t))Lx,\qquad L\sigma x=Lx.
$$

The operators commute and square to one. At $i,j,k$ they are
$1-2P,-1,2P-1$ respectively. Other labels act trivially. `onProbes`
therefore gives exact agreement for every selected subspace.
`beyond_reversal` excludes the identity and reversal span for this
example. The geometric swap of the two factors also fails to supply
the missing sign in combination with the identity
(`QuadricGraphOperators.outside_swap_span`). This comparison discards
all alternating probes, so it makes no claim of detecting a general
Hodge obstruction.

## What the graphs establish

[EndomorphismGraph](../../HodgeConjecture/Correspondence/EndomorphismGraph.lean)
extends the existing deck graph construction to $g:X\to X$ over $S$.
For separated $p:X\to S$ with integral source, the closed graph in
$X\times_S X$ is isomorphic to $X$. Take a base map from $S$ to a
field spectrum and require the source and pair structure maps locally
of finite type. `degree` gives the source's canonical degree.
`cycle_deck` and `chow_deck` recover the earlier deck constructions,
the latter for a Noetherian pair. `support_eq_iff` and
`cycle_pair_injective` separate distinct maps on raw graph cycles.

[QuadricExchangeGraph](../../HodgeConjecture/Realization/QuadricExchangeGraph.lean)
instantiates the absolute product and proves the graph degree is two.
The factor exchange has order two. Its generator squares to one in
the existing graph Chow algebra. Its nontriviality in that algebra
remains a separate question.
[QuadricGraphOperators](../../HodgeConjecture/Realization/QuadricGraphOperators.lean)
uses the pullback convention for $(\mathrm{id},g)$. On the span of
$\Delta,\Gamma_r$ the raw coefficient evaluation sends

$$
 b\Delta+(a-b)\Gamma_r\longmapsto W(a,b).
$$

`evaluate_product` gives componentwise multiplication of the weights
on the operator side. `graph_flip` is the comparison square for the
actual split flip correspondence and this graph cycle. These results
do not construct a general intersection product on $X\times X$.

For the pair quotient $Q$, `descent_iff` says a linear map on pair
Chow taking $[\Delta],[\Gamma_r]$ to $1,P$ exists exactly when

$$
 a\Delta+b\Gamma_r\in\ker Q\ \Longrightarrow\ a=b=0.
$$

Only its restriction to this span is prescribed. No canonical extension
to all correspondence classes is claimed.

## Remaining projection-degree identity

[GraphProjectionDegree](../../HodgeConjecture/Correspondence/GraphProjectionDegree.lean)
defines $D_\pi$ on raw cycles by linear extension of the generic
residue-field degree of $W\to X$ if dominant, and zero otherwise.
For the projections $\pi_1,\pi_2$ and a nonidentity idempotent $r$
one obtains

| Cycle | $D_{\pi_1}$ | $D_{\pi_2}$ |
| --- | ---: | ---: |
| $\Delta$ | 1 | 1 |
| $\Gamma_r$ | 1 | 0 |

A dominant idempotent on the integral separated source would be the
identity by cancellation on a dense image. This proves the zero entry
in `graph_snd_retraction`. `killsPrincipal_snd` uses the isomorphism
exchanging the two copies of $X$ to reduce the two descent tests to
the first. `independent_of_fst` proves that this one test suffices for
independence in pair Chow.

On the quadric, `degrees_weighted` recovers $(a,b)$ on the displayed
graph combination. `degrees_descend_iff` shows the specific extension
$z\mapsto W(D_{\pi_1}z,D_{\pi_2}z)$ respects rational equivalence on
the whole product exactly when $D_{\pi_1}$ kills principal relations.
This stronger test concerns that extension. The two-graph criterion
alone need not prescribe the values on other supports.

By `degree_principal` and `killsPrincipal_iff_dominant` the remaining
test for the quadric is as follows. For each integral closed threefold
$T\subset X\times X$ dominating the first factor and
$u\in\mathbb C(T)^\times$, prove

$$
 \sum_{\substack{W\subset T\ \mathrm{prime\ divisor}\\
                 W\to X\ \mathrm{dominant}}}
 \operatorname{ord}_W(u)\,
 [\mathbb C(W):\mathbb C(X)]=0.
$$

Here the weights in Lean are the finranks at the generic points,
and the coefficients are those of the existing scheme principal divisor.
Non-dominant carriers contribute zero by the checked reduction.
A possible next step is to compare these coefficients with the divisor
on the proper generic fiber over $\mathbb C(X)$. That comparison and
the general degree-zero identity remain open in this development.

## Verification

From the repository root run
`LEAN_NUM_THREADS=1 make LAKE='lake --no-cache' check-toric-fixed`.
Lean 4.35.0 passed all 248 import checks, the 5,343-job build and
31 examples. [The declaration audit](../ToricFixedVerification.lean)
checked 440 names including all 139 new public declarations in the
seven modules above. The allowed axioms are `propext`,
`Classical.choice` and `Quot.sound`.
