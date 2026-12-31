# Intended target and equivalence bridge

Updated 2026-12-31. See [GAP_MAP.md](GAP_MAP.md) for open inputs and
[CLAIM_LEDGER.md](CLAIM_LEDGER.md) for the scope of existing results.

## The statement to prove

For every smooth projective complex variety $X$ and every $p \ge 0$,

$$
\forall \alpha\in H_B^{2p}(X,\mathbb Q),\quad
\alpha_{\mathbb C}\in H^{p,p}(X)
\implies
\exists z\in \mathrm{CH}^p(X)_{\mathbb Q},\quad \operatorname{cl}_X^p(z)=\alpha.
$$

The isolated Lean target is
[`GeometricHodge.Statement cl`](../HodgeConjecture/Realization/GeometricHodgeStatement.lean).
Read it as a goal for the geometric family of maps `cl`. The family is an
argument. Quantifying over arbitrary linear maps or choosing one to make
the conclusion true would change the mathematical question.

* `Variety` ranges over small complex schemes smooth of a specified constant
  relative dimension $d$, with a closed immersion over the base into some
  polynomial Proj $\mathbb P^N_{\mathbb C}$. No connectedness condition is imposed.
* `At` uses rational Chow classes in signed dimension $d-p$ and rational
  singular cohomology in degree $2p$ of the canonical complex points.
  `mem_hodgeClasses_iff` tests the complexification through the constructed
  Betti-to-holomorphic map against the image of the truncated complex.
  This test is defined independently of the cycle map.
* Open inputs include constructing the genuine normalized cycle maps,
  identifying the comparison and filtration with the classical Hodge test
  in this generality, and proving generation. The cycle-type theorem
  supplies the additional inclusion for the older model via
  `statement_iff_forFamily`. The older `RationalHodgeConjecture` abbreviation
  concerns one model. The new statement fixes the family geometrically.

### Supported maps and filtered comparison

The [geometric criteria](working/0100-geometric-criteria.md) give a
conditional theorem for `Statement (fromLocalData A)`. No cycle map
is supplied. Codimension zero uses component indicators. Above the
dimension, both the source and the Hodge test space vanish. In the
remaining degrees the family requires supported traces, vanishing on
lower supports and principal-divisor residues. A separate rank bound
uses independent rational periods and integral supports of Hodge type.

The actual comparison on every `Variety` is injective, and bijective
when the rational Betti group in the degree is finite dimensional.
The classical interpretation still needs the geometric normalization
of the traces and periods and the positive-degree opposition theorem.
The [Lean audit](GeometricCriteriaVerification.lean) separates the
general result from the projective line and the quadric examples.

### Excluding a counterexample

Fix $X,p$, write $H$ for the rational Betti group, $E$ for the independently
defined Hodge subspace, $A=\operatorname{im}(\operatorname{cl})$, and
$q:H\to H/A$. The [bridge](../HodgeConjecture/Realization/GeometricHodgeBridge.lean)
gives two exact reformulations.

1. `statement_iff_no_counterexample` excludes $\alpha\in E$ with
   $q(\alpha)\ne0$. The original $\alpha$ can be nonzero and algebraic.
2. `statement_iff_mixed_zero` asks for a Chow witness $z$ killing the
   remaining mixed block. For $P_u(t,x)=(t,tu)$ and
   $C=1\times\operatorname{cl}$, [the calculation](../HodgeConjecture/Realization/Chow/GraphDiagonalComparison.lean)
   gives $P_\alpha C(1-P_z)=0$ and
   $(1-P_\alpha)CP_z(t,x)=(0,t(\operatorname{cl}(z)-\alpha))$.
   The calculation alone supplies no witness. `at_iff_cycle` allows a
   rational cycle representative of any Chow witness.

The following **conditional strategy** is separate from those equivalences.

* **Detect.** For a finite set of sheets take the residual subspace $R$ of
  split Chow correspondences with zero diagonal and a rational linear map
  $L$ from the correspondence algebra to $H$. [Coverage](../HodgeConjecture/Realization/Chow/SplitResidualObstruction.lean)
  is $E\subseteq A+L(R)$. Under coverage a counterexample forces some
  $i\ne j$ with $a=qL(E_{ij})\ne0$. The selected edge need not represent
  $\alpha$ or have Hodge type. [The edges themselves are nonzero](../HodgeConjecture/Realization/Chow/Examples/SplitResidualVanishing.lean).
  Vanishing of all their quotient images is equivalent to invariance of $qL$
  under single-label sign changes. Taking $L=0$ passes every vanishing test
  and leaves the entire coverage problem.
* **Localize.** [`ToricResidualExclusion.Support`](../HodgeConjecture/Realization/Chow/ToricResidualExclusion.lean)
  requires a map from a test scheme to the rational projective toric
  variety for each nonzero quotient vector, unchanged by negation and
  equivariant for the indicated flips on residuals. Flipping $i$ negates
  $E_{ij}$, so the assigned morphism is fixed by a nonidentity translation.
  [The difference ideal](../HodgeConjecture/Geometry/DiagonalFixedLocus.lean)
  is the unit ideal on the torus, since one moved character gives a unit
  difference. The affine argument follows the Jacobian
  project (`collision-ideals` at `7498c60`, `ConjugateFixedLocus.lean`).
  `counterexample_on_boundary` places every image point on the boundary.
  Equality of scheme morphisms matters. Setwise stability alone is weaker.
* **Exclude.** The boundary supports no composable pair of coordinates
  at the same point. In `at_of_opposite_support`, the two coordinates
  $i\to j$ and $j\to i$ at a single point suffice.
  A full supported pair orbit also suffices if some relabeling carries
  its first label to its second. The [orbit lemma](../HodgeConjecture/Geometry/DiagonalOrbitBoundary.lean)
  only needs that one pair. Pure relabeling is a distinct operation from
  translation or a semilinear descent action.

The geometric work left in this strategy is to construct $L$ with coverage
and the equivariant assignment, then justify simultaneous support for a
putative surviving edge. Two different points supporting opposite directions
do not suffice. If the residual is empty the edge test is vacuous and
coverage already asks for $E\subseteq A$.

### When coverage gives an equivalence

The [two inclusions](working/0077-residual-transport.md#both-inclusions-from-a-cover)
give $q(E)=qL(R)$ exactly when coverage holds and $L(R)\subseteq A+E$.
Under both conditions, `at_iff_offDiagonal_vanishing` makes the ordered
edge test equivalent to `At`. With just coverage and the cycle type
theorem $A\subseteq E$, one has $E=A+(L(R)\cap E)$. In that case
`at_iff_residual_on_hodge` tests all residual combinations landing in $E$.
For a family of specialization kernels, `at_iff_projected_kernels` records
the separate coverage, type and projector hypotheses.

The [common pullback criterion](working/0078-specialization-coverage.md)
tests coverage against the functionals factoring through every specialization.
If $s_i T_i=s_i$, it suffices to test the common fixed functionals for the
dual actions. With a known algebraic subspace and lifts for the kernels,
`at_of_invariant_tests` proves `At`. The [smooth quadric application](../HodgeConjecture/Realization/QuadricHodgeTarget.lean)
uses the sum of the two rulings and the contraction to the cone. It proves
the fixed target in codimension one for the product's existing cycle map.
Run `make check-quadric-specialization` to check this example.

[The same fixed diagonal in étale cohomology](working/0088-etale-diagonal.md)
detects the Betti specialization kernel by inverse image under the
ruling comparison for every nonzero choice of étale line class.
The map `aVanishingCycle` takes the difference of the two projection
pullbacks with a common input. Diagonal restriction kills it and
restriction to a ruling recovers the input. The equivariant projector
onto its image is unconditional.

[The site comparison](working/0089-etale-sites.md) identifies big-site Ext
with small-site sheaf cohomology in all degrees and respects coefficient
transitions. [The Kummer calculation](working/0090-kummer-line.md)
constructs a compatible class of exact order $\ell^n$ from the Laurent
transition on the projective line. Its rational image $u$ and the signed
class $v=p_2^*u-p_1^*u$ are nonzero. On the smooth quadric $X$,
$d^*v=0$ and $s^*v=u$ for $s(t)=(0,t)$.

For every fixed prime, `QuadricEtale.normalized_vanishing_line_of_prime`
identifies the entire diagonal kernel with $\mathbf Q_\ell v$ assuming
only that $H^2(X_{\mathrm{ét}},\mu_\ell)$ is finite of order at most
$\ell^2$. Equivalently it suffices to show surjectivity of
`QuadricEtale.kummerPair ℓ 1`. Lemma 5.14 and the finiteness theorem cited in the
[manuscript](../paper/main.pdf#page=72) give the estimate on paper.
The Lean proof still requires the countability input below.

[The collision criterion](working/0091-quadric-collision.md) isolates the
remaining Lean goal. The four chart restrictions have joint kernel of
order $\ell^2$, with exactly $\ell$ classes killed by diagonal restriction.
For a global class $x$ with $d^*x=0$, it suffices to prove
$j^*x=0$ on the first product chart $j:\mathbf A^2\to X$.
This is equivalent to agreement of the two pullbacks of $j^*x$ to
$\mathbf A^2\times_{\mathbf A^1}\mathbf A^2$ over one coordinate,
or to vanishing of the image of $j^*x$ in
$H^2(\mathbf A^2_{\mathrm{ét}},\mathbf G_m)[\ell]$.
The latter criterion only uses classes restricted from the diagonal kernel.

[The Kummer and chart comparison](working/0092-kummer-charts.md) proves
that the signed class generates the intersection of the diagonal kernel
with the four chart kernels, without a surface estimate. This holds
modulo $\ell^n$ for all $n$, integrally and over $\mathbf Q_\ell$.
The [sign calculation](working/0093-kummer-sign.md) identifies the
chosen generators. Taking the Kummer boundary before or after the
ordered cover boundary gives the same class, hence $(-1,1)$ for the
signed cycle in the two ruling coordinates.
The [common transition](working/0094-transition-chern.md) identifies
the integral Chern images on the projective line. The scheme de Rham
class of $dt/t$ corresponds to the positive Kummer family. The
degree-one Chow class of infinity recovers the signed cycle by the
same two pullbacks.
The [field extension calculation](working/0095-coefficient-extensions.md)
preserves this signed chart line over every extension of $\mathbf Q_\ell$.
Over $\mathbf Q_\ell(\sqrt{\ell})$, conjugation and ruling exchange
each negate $\sqrt{\ell}\otimes v$. Their composition fixes this vector
even though it fails ordinary coefficient descent. Testing the first
chart on the combined fixed locus of the full diagonal kernel is
equivalent to the original rational test.
For the rational line alone, `EtaleRuling.kernel_iff_rationalCorner`
reduces the remaining equality to $j^*x=0$ for every $x\in E(X)$
with $d^*x=0$. The rational criterion is still open in Lean.

The [residual quotient](working/0096-twisted-quotient.md) identifies
the combined fixed locus modulo the signed line with the kernel of
diagonal pullback on rational Tate modules of $H^2(\mathbf G_m)$.
Any failure is visible on one affine chart in a compatible sequence of
exact orders $\ell^n$, with one exchange sign on the surface. The
finite-coefficient comparison on the plane excludes this on paper.
Lean proves the topological vanishing. The
[slice argument](working/0097-plane-injectivity.md) proves injectivity
from countability of ordinary
$H^2((\mathbf A^3_{\mathbf C})_{\rm ét},\mu_\ell)$. Every nonzero
plane class would give distinct pullbacks for all complex parameters.
The countability assumption also yields the bijection of the two
Kummer coordinates at every level on the quadric. Countability follows
on paper from [Milne, Theorem 19.1(b)](https://www.jmilne.org/math/CourseNotes/LEC.pdf#page=123)
and remains open in Lean.

There is a second proof using [two lifts of one slice](working/0098-countability-by-field-descent.md).
The three-space group is a direct summand of the cokernel of pullback
from $\overline{\mathbf Q}$ to $\mathbf C$ on affine four-space at the
same level and in the same degree. Lean checks this splitting.
[Stacks 0F0B](https://stacks.math.columbia.edu/tag/0F0B) makes the
cokernel zero on paper. Lean now [identifies the map](working/0099-pullback-on-finite-tate-cohomology.md)
on extensions, including the pullback of the roots of unity. At degree
two and level one the remaining input is surjectivity of derived inverse
image on one Hom group. The field-invariance theorem remains external.

The [common fixed space calculation](working/0079-common-fixed.md) gives
the converse criterion. The fixed tests equal the common pullbacks iff
the variation images and specialization kernels have the same total span.
For rank-one differences, `at_of_reachable_variations` propagates lifts
along nonzero pairings given intertwining actions on Chow. On the smooth
quadric, `QuadricCommonFixed.target_of_one` uses just one normalization
and the geometric action. For split Chow correspondences, the fixed tests
factor through diagonal restriction exactly when the weights separate
the labels. Realizing such a family on a general variety remains open.

### When only combinations have Hodge type

The [restricted variation calculation](working/0080-restricted-variations.md)
uses a rational map $w$ to the filtration quotient with kernel $E$. For
$B\subseteq A\cap E$ and $E\subseteq B+D$, it suffices to realize
$D\cap E$. Choose a linear lift $r$ of the readings $w(D)$ into $D$.
Then $(1-rw)(D)=D\cap E$. For $D=L(R)$ the ordinary ordered-edge test
is exact on $(1-rw)L$. Equivalently one linear map must recover the
obstruction on every edge from its filtration reading. The lift exists
by linear algebra. Finding algebraic representatives of the corrected
classes is still a geometric problem.

### Transpose on the toric variety

[The toric support calculation](TORIC_RESIDUES.md) explains the
four-label smoothness obstruction, the transfer test on projected residues
and what survives under an equivariant refinement.

The [toric involution](../HodgeConjecture/Geometry/DiagonalTranspose.lean)
$\tau$ comes from $(n,m)\mapsto(n,-m)$ on the graded semigroup. It
exchanges $X_{ij}$ and $X_{ji}$. If an irreducible locus $Z$ contains
both $x$ and $\tau x$, choose a coordinate nonzero at $x$. Its reverse
is nonzero at $\tau x$. The two nonempty coordinate opens meet in $Z$,
so the relation $X_{ij}X_{ji}=h^2$ puts some point of $Z$ in the torus.
Consequently every irreducible locus in the boundary satisfies
$Z\cap\tau(Z)=\varnothing$ (`disjoint_transpose_of_boundary`).

On [split Chow correspondences](../HodgeConjecture/Realization/Chow/Examples/SplitTranspose.lean),
pullback by exchanging factors reverses convolution. For $i\ne j$ the
existing probes are $Q=-(E_{ij}+E_{ji})$ and $C=E_{ji}-E_{ij}$. Transpose
fixes $Q$ and negates $C$. Flipping label $i$ negates both. Together they
recover $E_{ij}=-(Q+C)/2$.

Let $Z_x$ be the closure of the assigned image for $qL(x)\ne0$, using a
nonempty irreducible test scheme. [The probe argument](../HodgeConjecture/Realization/Chow/ToricTransposeExclusion.lean)
asks for $Z_{x^t}\cap\tau(Z_x)\ne\varnothing$ when both residual images
survive. For either signed probe, sign independence gives $Z_{x^t}=Z_x$,
and flip equivariance puts $Z_x$ on the boundary. Disjointness therefore
excludes both probes. No transpose on the Betti quotient is required.

* `at_of_transpose_intersection` combines this criterion with coverage.
  `counterexample_forces_separation` identifies the separation that any
  hypothetical failure would require under the same coverage and support data.
* `meetsTranspose_iff_vanishes` records the logical cost. For a given
  assignment with irreducible source the intersection test is equivalent
  to vanishing. To make independent progress, construct the comparison
  and support family geometrically and derive the intersection from
  exchange of factors. `meetsTranspose_of_reparametrization` gives one
  sufficient law on the parameter scheme.

### Fixed families and the Hodge subspace

The [fixed-family calculation](working/0081-toric-fixed-vertices.md)
identifies simultaneous flip-fixed maps over $\mathbf Q$ with locally
constant choices of an ordered pair of distinct labels, for at least
two labels. This holds on nonreduced test schemes. On a connected
source a surviving signed probe therefore gives a unique vertex.

Suppose $U=R\cap L^{-1}E$ is stable under label flips and transpose.
A Chow correspondence on the split scheme of ordered pairs projects
onto exactly $U$. For a suitable section $r$ its action $P_U$ satisfies
$(1-rw)Lx=L(P_U x)$ on $R$. With the coverage above, the remaining test
is algebraicity on $X$ of the signed probes of Hodge type. A geometric
intersection argument on just those probes would suffice. A constant
vertex already satisfies the basic support laws, so an independent
transport argument is essential for this route.

The [factor-exchange calculation](working/0082-vertex-transport.md)
shows that a flip-fixed family can intertwine transpose with a parameter
map precisely when the corresponding ordered labels reverse. Some such
family exists exactly when the parameter map exchanges a clopen subset
with its complement. A different construction joins any vertex to its
opposite by a finite rational curve through the torus identity. All
ordered vertices thus have the same rational zero-cycle class $v$.
Sending ordered edges to these classes kills the alternating probes
and sends every symmetric probe to $-2v$. Applying this calculation to
$X$ requires comparison modulo algebraic classes on the selected lines.

The [alternating Chow projector](working/0083-alternating-lift.md)
cuts out exactly the selected cubic span. A linear reading on a
subspace $D$ detects the moving part if its kernel in $D$ is fixed by
exchange $T$. On selected differences $x$ with $x+Tx$ algebraic, it
suffices to match the reading of $x$ with that of an algebraic class
whose exchange is also algebraic. A scalar test needs one such sample
with nonzero reading. On the quadric this recovers the difference of
two actual cycles.

[The toric readings](working/0084-toric-readings.md) use the two
endpoint flips to isolate a pair and reversal to separate its signs.
If $U\cap\ker L$ is stable, these operations descend to $L(U)$ and
the alternating readings vanish exactly on the fixed subspace.
On the quadric the descended reading is $-1/2$ times restriction
to the conjugation graph.

A separate criterion assumes stability of
$U\cap L^{-1}(\operatorname{im}\mathrm{cl})$. A single input in $R$,
chosen before $L$, then suffices
for the covered Hodge target. One must realize its image after the
compatible filtration correction. The two stability conditions concern
different subspaces. For general $X$ neither stability nor a geometric
representative of the corrected sample follows from the toric action.

[Operators on cycles](working/0085-algebraic-stability.md) give a way
to prove the second stability. Suppose the raw, Chow and Betti
operators commute with passage to Chow and realization. For each
generator $g$ it suffices that $P_{g,H}Lb-Lgb$ be algebraic on the
selected signed probes $b$. Exact equality gives kernel stability as
well and recovers both signed cycles from one full sample. On the
quadric the two flips are negation and scheme exchange sends the
vertical fiber $v$ to $h$. The recovered cycles are $-(v+h)$ and
$h-v$ before taking Chow classes.

[Three-label flips](working/0086-graph-flips.md) use the two symmetric
readings at $ij$ and $jk$ as ruling coordinates on the quadric. Reversal
fixes both. Flipping $i$ negates only the first. The retraction
$r(x,y)=(x,0)$ gives the Betti operator $1-2r^*$, compatible with the
corresponding divisor Chow projection and a chosen cycle lift. The
graph cycle is $\Delta-2\Gamma_r$.

[Projection degrees on the quadric square](working/0087-generic-fiber.md)
now descend modulo rational equivalence over any field. On each
dominant threefold the generic fiber is an integral curve in the
quadric over the function field. A finite projection to a ruling and
the weighted product formula give degree zero on its principal divisors.
Over $\mathbb C$ the resulting pair of degrees $D$ has the section
$(a,b)\mapsto b[\Delta]+(a-b)[\Gamma_r]$. The degree-based operator
realizes the label flips on this summand. It sends the exchange graph
and the diagonal to the same operator, so the general geometric
correspondence action requires further information.

Run `make check-toric-fixed` for the
[examples and axiom checks](ToricFixedVerification.lean).

### Verification

The [scheme and action proofs](https://github.com/what-social-construct/HodgeConjecture/commit/52747980c406ca9a719c71dcd500f96a641219bc)
at `5274798` build on the [finite split model](https://github.com/what-social-construct/HodgeConjecture/commit/f52fca41243a485952f151e57f50c0489388cfc0)
at `f52fca4`. The [target and conditional transpose criterion](https://github.com/what-social-construct/HodgeConjecture/commit/3fa02a8248da564c2a8cf11f019bedd82cb8085b)
are checked at `3fa02a8`.

The [Lean checks](GeometricHodgeVerification.lean) specialize `At` to the
existing projective line cycle map in codimension one and test nonzero
edges and signed probes, the empty residual, and failure of coverage for a
zero comparison. They also test the restricted comparison and an empty
family of specialization kernels, cancellation in a model filtration
and independence of the section used in the corrected edge test.
The audit checks 143 named declarations against the standard Lean axioms.
Run from the repository root.

```sh
lake build HodgeConjecture.Realization.GeometricHodgeBridge \
  HodgeConjecture.Realization.RestrictedHodgeVariations \
  HodgeConjecture.Realization.DeRham.ProjectiveLineCanonicalComparison \
  HodgeConjecture.Realization.DeRham.ProjectiveLineHodgeCycleClass \
  HodgeConjecture.Geometry.ProjectiveLineSmooth
lake env lean research/GeometricHodgeVerification.lean
python3 scripts/check_layers.py
```

## 0. Operative plan: Chow to Betti first

Planning decision (2026-09-17): start from the actual Chow--Betti cycle map,
then ask:

> For which varieties \(X\), and which codimensions \(p\), does our
> geometric construction generate the rational Hodge classes?

The organizing data are
\(\operatorname{cl}_X^p:\mathrm{CH}^p(X)_{\mathbb Q}\to
H_B^{2p}(X,\mathbb Q)\), with Hodge membership specified independently.
Compare candidates by the algebraic cycles we can construct and their image
under this map. Establishing the map and its compatibility
is distinct from showing that the construction generates every Hodge class.
The [Chow-class witness checkpoint](working/0058-chow-class-witness.md)
records the current generation gap and the next concrete geometric test,
without changing the arbitrary-variety target.
For that first product test, the two zero-fiber classes now form a proved
basis of the actual ordinary rational degree-one Chow quotient of
P¹ × P¹, and their supported Gysin images form the proved singular H²
basis. The resulting fiber-normalized Chow-to-Betti map is unconditional
for this product. General natural cycle maps and arbitrary-variety
prescribed-class coverage remain separate obligations.

### Current checklist (2026-11-10)

1. **Completed:** consolidate the duplicated objects and proofs in the
   shared cycle, cochain and commutative-algebra layers.
2. **Completed as a framework, with P¹ geometric instantiation:** construct
   the rational Hodge target independently of the cycle map.
3. **Completed:** prove Tate-block Hodge compatibility and feed it into
   the existing conditional graph-projector equivalence. The
   [bridge checkpoint](working/0038-tate-hodge-graph-bridge.md) proves that
   the original e_α preserves the actual product filtration exactly when
   α belongs to the independently defined rational type-(p,p) target.
4. **Open:** general geometric Betti–de Rham comparison and purity, giving
   the target framework its intended interpretation beyond the proved cases.
   The [canonical scheme target checkpoint](working/0039-canonical-scheme-betti-target.md)
   completes actual complex-point topology, the all-degree Betti functor,
   affine/P¹ model identifications and the existing P¹ period/purity on
   that target. The [holomorphic checkpoint](working/0040-holomorphic-derham-local-poincare.md)
   constructs the all-degree analytic sheaf complex on coordinate spaces,
   the actual constant-sheaf comparison and the degree-one Kähler map.
   The [higher-degree checkpoint](working/0041-higher-degree-holomorphic-poincare.md)
   proves the actual radial identity dK + Kd = id and local exactness in
   every positive degree. The same comparison is now a full sheaf
   quasi-isomorphism in every coordinate dimension. The
   [analytic atlas checkpoint](working/0042-canonical-analytic-atlas.md)
   constructs compatible native complex analytic charts on the same points
   for smooth schemes of fixed relative dimension, proves regular-function
   and morphism holomorphy, and constructs actual evaluation algebra maps.
   The [forms descent checkpoint](working/0043-holomorphic-forms-descent.md)
   constructs the intrinsic forms sheaf and differential through this atlas,
   and the all-degree algebraic forms map, compatible with d and restriction.
   The [intrinsic Poincaré checkpoint](working/0044-intrinsic-holomorphic-poincare.md)
   constructs the actual chart complex identifications, local intrinsic
   primitives and full constant-sheaf quasi-isomorphism. The
   [singular sheaf checkpoint](working/0045-singular-cochain-sheaf-resolution.md)
   reuses the original rational singular cochains to prove their local
   constant-sheaf resolution on the same analytic points. The
   [arbitrary-cover checkpoint](working/0046-arbitrary-open-cover-small-chains.md)
   proves the original indexed small-chain and cochain comparisons and
   acyclicity of the existing per-cover vanishing kernel. The
   [global-kernel checkpoint](working/0047-global-sheafification-kernel.md)
   identifies the actual global unit's kernel with locally zero original
   cochains and proves its native categorical kernel acyclic in every
   degree. The [global-unit checkpoint](working/0048-global-singular-sheaf-sections.md)
   proves degreewise surjectivity and a quasi-isomorphism of the existing
   unit to termwise global sections on paracompact Hausdorff spaces,
   with those hypotheses proved for canonical affine spaces and P¹.
   The [open-restriction checkpoint](working/0049-open-singular-sheaf-restrictions.md)
   proves actual section lifts on paracompact Hausdorff opens and native
   flasqueness of the same cochain sheaves when every open is paracompact.
   Locally compact second-countable Hausdorff spaces satisfy this condition,
   with those properties proved for canonical affine spaces and P¹.
   The [derived-vanishing checkpoint](working/0050-flasque-derived-sections.md)
   now proves positive derived-section vanishing for each original sheaf
   term on every open, in the actual module-valued coefficient category.
   The [whole-complex checkpoint](working/0051-singular-derived-comparison.md)
   proves that the existing bounded-below comparison is invertible for
   this entire complex, with its original homology maps in every integer degree.
   The [rational composite checkpoint](working/0052-rational-singular-constant-sheaf-comparison.md)
   assembles the existing global unit, whole-complex comparison and local
   resolution into an isomorphism from the original rational singular group
   to actual right-derived sections of the original rational constant sheaf,
   in every nonnegative degree under the proved topology hypotheses.
   The canonical P¹ generator remains nonzero in that derived target.
   The [complex-coefficient checkpoint](working/0053-complex-coefficients-holomorphic-comparison.md)
   now identifies actual derived sections of the native complex constant
   sheaf with intrinsic holomorphic hypercohomology. Original constant-sheaf
   coefficient inclusion constructs a complex-linear map from the existing
   tensor complexification of rational Betti cohomology to that target.
   Rational-diagonal zero detection and a nonzero image of the original
   P¹ generator are proved. The [finite-cohomology coefficient step](working/0054-finite-cohomology-coefficient-change.md)
   now proves that literal coefficient evaluation on the original singular
   cochains induces an isomorphism to unrestricted complex-functional
   cohomology whenever the original rational group in that degree is finite
   dimensional. Chain modules may be infinite. The
   [complex singular sheaf checkpoint](working/0055-complex-singular-derived-comparison.md)
   now identifies those unrestricted complex cochains with derived sections
   of the native complex constant sheaf under the stated topology hypotheses.
   The original coefficient map commutes with the rational and complex
   sheaf resolutions and global units. Their separately named cochain-induced
   composite to intrinsic holomorphic hypercohomology is invertible under
   finite rational cohomology and those topology hypotheses. Its generic
   identification with the exact holomorphic comparison remains open. The
   [canonical P¹ step](working/0056-projective-line-holomorphic-comparison-iso.md)
   independently proves that exact original map invertible in degree two,
   using one-dimensional coordinates and its nonzero generator image.
   General invertibility and scheme point-topology
   properties remain open. Proper algebraic/analytic
   comparison, the general period isomorphism and purity remain open.
5. **Open:** actual Chow construction and detection, correspondence-action
   comparisons and class-dependent coverage beyond the P¹ × P¹ product
   realization. The
   [filtered defect detector](working/0037-filtered-projector-defect.md) is
   a completed supporting construction for the boundary-vanishing branch;
   its geometric realization and boundary control remain open.

This is the active checklist. The numbered SP continuation and historical
construction notes below retain their recorded scope.

### Current constructions

The [holomorphic construction](working/0040-holomorphic-derham-local-poincare.md)
reuses native alternating coefficients, bundled complex-smooth sections
and the exterior derivative. Restriction compatibility, d² = 0 and the
constant augmentation are proved. The
[higher-degree radial operator](working/0041-higher-degree-holomorphic-poincare.md)
is complex smooth and satisfies dK + Kd = id in positive degree. It gives
local primitives and the full sheaf quasi-isomorphism in every coordinate
dimension, specializing to the original segment primitive in degree one.
The original Kähler universal property supplies
da ↦ d(φ(a)) for a genuine holomorphic algebra map, with actual polynomial
evaluation constructed. The
[canonical analytic atlas](working/0042-canonical-analytic-atlas.md) now
constructs the native complex manifold structure for smooth schemes of
fixed relative dimension, with actual regular-function evaluation algebra
maps and analytic scheme morphisms. The
[forms descent](working/0043-holomorphic-forms-descent.md) now constructs
intrinsic forms, their sheaf complex and the all-degree algebraic forms
map using the same section algebras and exterior powers. Pullback,
restriction and differential compatibility are proved. The
[intrinsic comparison](working/0044-intrinsic-holomorphic-poincare.md)
now identifies the complex in charts and transports the actual local
primitives and local constants, proving the native constant-sheaf map
is a full sheaf quasi-isomorphism. The
[singular sheaf resolution](working/0045-singular-cochain-sheaf-resolution.md)
now proves the corresponding rational local resolution using the original
singular cochains. The subsequent global and complex-coefficient stages
are recorded through 0055. The
[arbitrary-cover comparison](working/0046-arbitrary-open-cover-small-chains.md)
now supplies the original small-chain/cochain quasi-isomorphisms and
acyclic per-cover vanishing kernels. The
[global-kernel comparison](working/0047-global-sheafification-kernel.md)
identifies the existing unit's kernel with locally zero original cochains
and proves its native categorical kernel acyclic. The
[global-unit comparison](working/0048-global-singular-sheaf-sections.md)
now proves surjectivity and the original unit's quasi-isomorphism to
termwise global sections on paracompact Hausdorff spaces. Canonical
affine spaces in every dimension and the original P¹ satisfy those
hypotheses. The [open-restriction step](working/0049-open-singular-sheaf-restrictions.md)
now proves native flasqueness of the existing cochain sheaves under the
stated open-subspace conditions, verified for canonical affine spaces
and P¹. The [derived-vanishing step](working/0050-flasque-derived-sections.md)
now proves zero positive derived sections of every original sheaf term,
on every open. The whole-complex, rational constant-sheaf and complex
constant-sheaf comparisons are completed in 0051–0055. Equality of the
cochain-induced and original holomorphic maps, general scheme point-topology
properties, proper algebraic/analytic comparison and general purity remain open.

The [filtered defect checkpoint](working/0037-filtered-projector-defect.md)
now constructs M_q = ℚ[T]·(q²−q) inside the same original compactified
algebra, with T acting by q. Its finite-stage degree filtration is
exhaustive and its finitely presented carrier detects actual idempotence.
The original restriction kills every stage; Chow localization supplies
boundary-image membership. The parameter is an algebraic action variable,
not an identified boundary or twistor parameter. Constructing a geometric
filtered realization with sufficient detection and boundary control
remains the next vanishing comparison; the detector alone proves no
general projector extension or Hodge-class coverage.

The [general target checkpoint](working/0036-filtered-hodge-target-and-vanishing.md)
now constructs rational type-(p,p) targets from a pure rational Hodge
structure on the actual tensor complexification, independently of cycles.
The scheme adapter transports the existing derived de Rham filtration to
actual rational singular cohomology through an explicit comparison. The
existing P¹ model is a proved pure instance and uses this shared target.
The [canonical target](working/0039-canonical-scheme-betti-target.md) now
constructs the actual analytic point topology and singular Betti functor,
and identifies the original P¹ comparison with that target. Constructing
the general geometric period comparison and proving purity remain open. The
Tate/Hodge bridge now uses this target without supplying an arbitrary
Hodge-class subspace or an unproved graph/Hodge compatibility premise.
The same checkpoint compares the boundary-vanishing
mechanisms in this repo, the Jacobian collision repo and Yun's §7; a
geometric filtered family detecting our actual defect remains open beyond
the proved algebraic detector described above.

The [2026-11-05 affine de Rham checkpoint](working/0022-affine-derham-trace-comparison.md)
constructs the actual affine complex and a degree-zero trace on finite free
formally unramified algebras. The finite split complex specialization has
proved Chow/de Rham/complexified-Betti squares. It does not extend the
realization or the prescribed-class coverage to positive-dimensional varieties.
The [affine-line extension](working/0024-affine-line-betti-comparison.md)
now identifies actual algebraic and complexified rational Betti cohomology in
degree zero for `ℂ[X]`, with original point topology, polynomial pullbacks
and multiplication. This supplies a bounded positive-dimensional comparison;
higher-degree realization and prescribed-class coverage remain open.
Galois actions, projectors and compactification are construction mechanisms
to introduce when the chosen geometry needs them.

The current [positive-degree implementation](working/0026-positive-degree-cycle-realization.md)
prioritizes the ordinary cycle map. The actual two-chart projective line
now carries a Čech first-Chern map, invariant under both local
trivializations and nonzero by Laurent residue in actual total degree-two
homology. Its ordinary Chow-source map is now constructed directly through
the original principal-relation quotient on the actual projective line,
using the proved global principal-divisor degree cancellation.
The [scheme checkpoint](working/0027-projective-line-scheme-comparison.md)
now identifies this same target with actual scheme de Rham hypercohomology
over a field. The comparison is fixed by actual restrictions, affine
acyclicity, the signed Mayer–Vietoris boundary and the derived inclusion;
the original ordinary cycle maps commute with it.
The [Betti-input checkpoint](working/0028-projective-line-betti-inputs.md)
constructs the actual affine-atlas topology on P¹(ℂ), proves its homeomorphism
with native `OnePoint ℂ`, and constructs rational singular cochains in every
degree with the existing H⁰ identification. Separately, actual Laurent
circle integration descends to scheme H² and has Chern period `2πi`;
its normalized ordinary rational Chow period is rational degree.
The [small-chain checkpoint](working/0029-small-singular-chains.md)
constructs barycentric subdivision on the actual rational singular complex,
its explicit local chain homotopy and uniform finite-chain shrinking for a
two-open cover. The actual small-subcomplex inclusion supplies the homology
comparison; the small cochain gluing sequence has proved exactness and
connecting maps. The [full cohomology checkpoint](working/0031-singular-cohomology-mayer-vietoris.md)
now proves exact unrestricted rational dualization, identifies dual chains
with the original cochains and constructs full singular Mayer–Vietoris.
Its maps are the original continuous pullbacks on actual subtype spaces,
with the first-minus-second difference and degree-zero injection proved.
The [circle/P¹ calculation](working/0032-circle-projective-line-singular-cohomology.md)
now computes actual rational singular H¹ of the circle and H² of this
original P¹ as rational lines. Both generators are actual Mayer–Vietoris
boundaries; the P¹ map uses the original affine charts and radial overlap
pullback. The [positive boundary-period checkpoint](working/0033-oriented-boundary-period-comparison.md)
now pairs the original circle generator with an actual counterclockwise
two-arc singular cycle and proves the value is +1. The resulting P¹
boundary pairing extends to the genuine tensor complexification of its
actual rational singular H². The actual analytic period uniquely fixes
a bounded equivalence from actual scheme de Rham H² to this target;
its Chern factor is `2πi`. Period normalization gives the square for
independently constructed ordinary Chow-to-singular maps.
The [Hodge-filtration checkpoint](working/0034-projective-line-hodge-filtration.md)
now constructs the actual degree-filtered sheaf complex and defines Fᵖ by
the image of its original derived inclusion. For P¹ H² over any field,
F⁰ = F¹ = H² and F² = 0, by original sheaf vanishings and the actual
degree-one inclusion. The bounded complex period map identifies this
geometric filtration with the independently defined Betti decomposition;
canonical tensor conjugation recovers type (1,1). The fixed-codimension
model now uses this actual geometric rational Hodge subspace and the
independent ordinary cycle map, with an explicit infinity-class witness
for every target class.
The [zero-point Gysin checkpoint](working/0035-projective-line-zero-point-gysin.md)
constructs actual relative singular cochains and open-cover excision. The
positive circle boundary gives the local Thom class in H²(ℂ, ℂ∖{0}).
The original finite chart and inverse excision carry it to cohomology
supported at the actual P¹ zero point; forgetting support sends it to
the existing positive generator. This gives an isomorphism from actual
point H⁰ to P¹ H² and identifies its unit with the ordinary cycle-class
image of the original scheme zero-point Chow class. Both ordinary maps
factor through this distinguished-point Gysin and the actual Chow degree.
The next comparison is transport to other points and chart independence.
General analytic/Gysin comparison, Hodge comparison and degeneration beyond P¹,
and class-dependent coverage remain open. A rational coordinate alone
would supply none of these geometric identifications.
The singular functor still does not carry a topological cover
directly to a union of all singular simplices; the proved subdivision
argument supplies that comparison on homology. Generality beyond P¹ and
Hodge-class coverage remain open. Logarithmic higher-Chow ideas support
this selected ordinary target.

Completed graph-Chow step (2026-11-05): resume the original marked-Galois
spine recorded in the [canonical diagram](archive/planning/0006-lean-spine-manuscript-outline.md)
and [algebraic decomposition](archive/planning/0003-hodge-target-equivalence.md).
The sheet algebra decomposes multiplicatively as `ℚ × E_corner`; the later
constant-unit shear is a separate linear coordinate change. Normal/Galois
closure and selector extension do not supply the missing Chow realization
or the residual map with a prescribed cohomological action.

The [graph-Chow checkpoint](working/0025-graph-chow-convolution.md) constructs
actual canonically graded deck graph classes, their geometric left/right
Chow pullbacks, and convolution on precisely their Chow-generated submodule.
Group-algebra idempotents therefore give actual graph-generated Chow
projectors. Closed pushforward also places the relative graphs in the
absolute product over the field. Applying this to a chosen compactified
normal cover still requires its precise hypotheses and open comparison;
the prescribed Betti action and class-dependent residual map remain open.
This is the selected bounded step toward that spine, not a replacement
of the independently specified Hodge target by an algebraic decomposition.

Retain smooth projective complex varieties as the main setting. An auxiliary
cover is a construction choice, not a restriction in the target statement;
abelian-covered varieties remain an optional worked subclass. The immediate
question is which geometric properties let us construct cycles representing
the relevant Hodge classes upstairs. The universal target in section 1 is
unchanged. This section controls the work order; section 6 records construction history and detailed
dependencies, not a competing queue. Implementation checkpoints below are
**planned**, unless explicitly marked completed.

Working rule reaffirmed (2026-09-29): work backward from the target
equivalence and fill its geometric inputs, rather than creating parallel
constructions or another abstract reformulation. Standard commutative
algebra and tensor-product facts are reused from Mathlib. A new adapter
must retain the existing maps and identify the next missing comparison.
For the current step, the canonical geometric object is the original
`Y ×_X Spec E`; its tensor spectrum is a proved presentation, not a
second independently chosen fiber. The existing normal closure and
marked embedding remain fixed.

**Completed baseline:** SP63 proves surjectivity of actual raw/graded cycle
restriction and integral/rational Chow restriction. The full build,
734 declaration checks, 565 examples and 626 selected axiom reports pass.
The four new declarations use only the standard three logical axioms.
The existing target equivalence and finite split model are retained.

### G2a. Arbitrary-class recipe generation (SP94)

**Completed SP94:** the bounded checkpoint formalizes the condition before returning
to the Galois comparison. In
`Realization/Chow/UpstairsGeneration.lean`, `HodgePullbackGeneratedBy` is

\[
 p_i(V_{\mathrm{Hdg}})\subseteq
 \operatorname{im}(\operatorname{cl}_i\circ r_i).
\]

Its proved elementwise form asks for a coefficient `c` with
`cl_i (r_i c) = p_i α` for each Hodge class `α`.
`ClassDependentChowBettiGeneration` allows the index as well as the
coefficient to depend on `α`, with all recipe and realization maps fixed
before the quantifier. Neither definition asks for all upstairs Hodge
classes or all upstairs cohomology to be generated.

Reuse `RationalDegreeTransfer HY HX` with `pull : HX → HY` and
`push : HY → HX`. For each index, require its positive degree `d_i` and
`push_i ∘ pull_i = d_i • id`, together with a Chow pushforward `s_i`
satisfying `cl_X ∘ s_i = push_i ∘ cl_i`. The proved conditional endpoint
`rationalHodgeConjectureAt_of_classDependentChowBettiGeneration` exhibits
`d_i⁻¹ • s_i (r_i c)` as the downstairs cycle. This is an implication
for supplied maps, not an actual geometric realization or a proof of the
generation condition. No unused scheme morphism, new projector structure,
residual-surjectivity hypothesis, or global axiom is introduced.

The live continuation order supersedes the historical local “next” notes
below:

1. Following SP95/SP96's full base and marked deck-group equivalences
   and SP97/SP98's actual generic-fiber and tensor base-change identifications,
   SP99 identifies the split sheet spectrum over the same `N` with that
   original fiber and identifies its marked point. SP100 identifies the
   individual coset evaluation points with the original geometric orbits,
   using the existing normal-stalk input for the marked refinement.
   Keep arbitrary geometric fibers as a separate subsequent statement.
2. SP101 builds degree-weighted finite pushforward on actual finite cycles,
   with graded restriction for explicitly compatible dimension functions.
   SP102 discharges canonical grading compatibility. SP103 proves local
   residue-degree weighting for the existing length-orders. SP104 proves the
   semilocal sum, determinant comparison and norm/principal-quotient length
   formula without a free-module assumption. SP105 identifies the localized
   quotients and interprets their lengths as the existing local orders.
   SP106 derives the semilocal hypotheses and compatible localization actions
   and proves 02MJ for every nonzero fraction. SP107 proves the finite scheme
   principal/norm identity and integral/rational Chow descent of this same
   map. SP113 proves composition and identity for these same finite cycle
   and integral/rational Chow maps, using actual residue-degree towers and
   image composition. The [finite flat checkpoint](working/0021-finite-flat-chow-transfer.md)
   proves actual integral/rational Chow pullback and its geometric-rank
   degree law, and instantiates positive-degree Chow transfer. Build the actual
   same-cover Chow--Betti maps and prove the displayed
   degree and cycle-class laws; derive normal stalks from the selected
   smooth geometry where required.
3. Construct the recipes and prove generation for the intended `X,p`.
   Only then apply the descent theorem to the geometric Hodge target.

**Completed SP95:** `functionFieldMapOfDominant_fromSpecStalk` identifies
actual pullback with the generic-stalk square, and
`eq_of_functionFieldMapOfDominant_eq` uses relative separatedness to give
extensionality. The same normalization is integral and affine over `X`,
so generic pullback determines its deck transformations for arbitrary
`N/K(X)`. For finite `N/K(X)`, reconstruct
`b_N(d) = e_N ∘ (d⁻¹)^* ∘ e_N⁻¹`. It fixes the actual base embedding.
SP93's inverse-pullback comparison and extensionality prove
`a_N(b_N(d)) = d`. With the old faithfulness theorem this gives
`gluedNormalizationDeckEquiv`, whose forward map is literally the old
action and whose inverse is that reconstruction. The checkpoint does
not add separability, base normality, or a new normalization model.

**SP96:** the converse to SP90's inclusion uses actual generic pullback
and SP93's marked comparison. Under finite dominant `p:Y→X`, integral
`X/Y`, and normal stalks of `Y`, one has `λ ∘ a_N(σ) = λ` iff
`σ ∈ H`, where `H` fixes the original embedding `ι:K(Y)→N`.
SP90 supplies the reverse implication, so no second relative-separatedness
proof is needed. For arbitrary `d ∈ Aut_X(Z_N)`, the equivalent condition
is `b_N(d) ∈ H`. The original marked action is then a `MulEquiv`
`H ≃ Aut_Y(Z_N)`. Its inverse privately regards a marked deck map as a
base deck map through `p ∘ λ = μ_N` and uses the same inverse-deck
pullback. There is no replacement marking, action or public forgetful
package, and no additional separability or base-normality hypothesis.

The next bounded comparison must specify the actual geometric fiber,
its base point and the maps carrying the existing coset labels and
inverse-pullback action. Separate that statement from transitivity or
simple transitivity; use finite-etale/separability hypotheses only where
the selected fiber argument requires them. SP96 proves neither a
fiber/coset identification nor a torsor theorem, and does not invoke
fixed-field equality. Neither deck-group equivalence proves the upstairs
cycle-generation hypothesis.

**Completed SP97:** the existing commutative generic-stalk square
`Spec K(Y) → Y` over `Spec K(X) → X` is a pullback for finite dominant
`p` between integral schemes. `FiniteFunctionField.lean` proves the
actual affine function-field pushout; `GenericFiber.lean` passes to
spectra and composes with the affine restriction square. The generic
germs identify the outer maps with the original generic-stalk maps.
No replacement abstract fiber, cover, marking or algebra structure is
introduced. The canonical comparison to `Y ×_X Spec K(X)` is obtained
from the existing `IsPullback.isoPullback`, not a new public package.
Normality, etaleness and separability are not required for this step.

**SP98:** for any commutative `K(X)`-algebra `E`, the tensor-product
spectrum square composed with SP97 using `IsPullback.paste_horiz` gives
`Spec(E ⊗_{K(X)} K(Y)) ≅ Y ×_X Spec E`. The first projection is
`Spec(includeRight)` followed by the actual upstairs generic-stalk map;
the second is `Spec(includeLeft)`. The existing `IsPullback.isoPullback`
and its projection lemmas give the comparison, without an additional
public isomorphism or associativity wrapper. The original scalar map
`κ_p` is retained. No field, separability, finiteness or nontriviality
condition is needed on `E`.

**SP99:** `GenericSplitFiber.lean` specializes to the original `N_p`.
It applies `Spec` contravariantly to the existing
`normalClosureTensorGenericSheetsEquiv` in `SelectorComparison.lean`
and composes with SP98, giving
`ψ_p : Spec(N_p^{G/H}) ≅ Y ×_X Spec N_p`.
The original `D=functionFieldNormalClosureData p`, field and marking
are retained. Finite formal unramifiedness (in particular, finite
etaleness) supplies actual separability via `SeparableFunctionField.lean`.
The two projection formulas use the original sheet embeddings and the
constant-function map. The old augmentation square proves that the
base-sheet point maps to the pullback lift of
`Spec D.embedding ≫ Y.fromSpecStalk η_Y` and the identity on `Spec N_p`.
No new evaluator or splitting is defined; only the canonical geometric
comparison and its map laws are added. No example-module import,
normal-stalk, Noetherian or perfect-field premise is used.

Dependency clarification (2026-09-29): the bare multiplication map
`μ:L⊗_K L→L` and its diagonal ideal exist without separability. The
normalized diagonal element satisfying `μ(e)=1` and
`(1⊗ℓ-ℓ⊗1)e=0` for every `ℓ` is stronger. Mathlib's existing
`Algebra.FormallyUnramified.iff_exists_tensorProduct` characterizes
formal unramifiedness by these identities under essential finite type;
`Algebra.FormallyUnramified.iff_isSeparable` gives its equivalence with
separability for the finite field extension here. An arbitrary idempotent
or an arbitrary splitting as vector spaces is not that condition.

Our starting cover is formally unramified (in particular, finite etale
in the selected geometric route). `SeparableFunctionField.lean` transfers
this property to the actual generic extension by localization and derives
separability using Mathlib. It does not use the project sheet splitting or
collision decomposition. Those constructions then use the same input or
its derived separability. Thus SP99 adds no independent separability
assumption and claims no new proof of the separability criterion. Using a
diagonal element obtained from separability to establish that same
separability would not discharge a missing hypothesis; that is not this
dependency chain.

**SP100:** `GenericSplitFiberAction.lean` applies the existing `Pi.evalAlgHom`
at each sheet to SP99's two projection laws. The point
`ξ_{p,s}=ψ_p ∘ Spec(ε_s^{N_p})` has projections
`ι_{η_Y} ∘ Spec(D.sheetEmbedding s)` and `id`.
No normality is required for these formulas. Using the original normal
stalks of `Y`, write `γ_{N_p}=ι_{η_Z} ∘ Spec(e_{N_p})`, with the
existing field comparison `e_{N_p}` and the same glued normalization.
Then the full point equality is

\[
 \xi_{p,gH}=\langle\lambda\circ a_{N_p}(g^{-1})\circ\gamma_{N_p},
                 \mathrm{id}_{\operatorname{Spec}N_p}\rangle.
\]

The equality of maps to `Y` is proved without formal unramifiedness:
generic-stalk naturality, the old inverse-action field formula and the
old marked field formula identify it with `Spec(g ∘ ι)` followed by
the generic map of `Y`. Finite formal unramifiedness is used only for
the split-fiber isomorphism and its evaluation-point statements.
No new point type, evaluator, action, field or geometric comparison
isomorphism is introduced. Further base change to a specified algebraic
closure remains separate.
Use the existing evaluation maps; if an explicit disjoint-union
presentation is needed, Mathlib's `AlgebraicGeometry.sigmaSpec`, its
finite-index isomorphism instance and `ι_sigmaSpec` already supply it.
Do not construct a second sheet scheme.
Keep `ι` as the marked basepoint:
the label `gH` means `g ∘ ι`, so the scheme-side map uses the original
`a_N(g⁻¹)` before `λ`, with the generic point map included. This orbit
formula does not assert that `G` acts by deck maps on `Y` when `H` is
not normal, nor establish equivariance for an unspecified action on the
whole base-changed fiber.

SP99/SP100 discharge the named split-spectrum, marked-point and individual
sheet/orbit consumers. SP101 starts the next stage of the existing live order
with actual finite cycle pushforward. Continue to same-cover Chow
pushforward and Betti pullback/trace, proving their degree and cycle-class laws.
Do not substitute another abstract compatibility package for that geometric
work. Degree-zero split examples remain examples, not arbitrary-codimension
realization. Introduce an all-points classification or torsor theorem only
when its precise consumer needs it. These geometric identifications do
not themselves prove a Chow--Betti generation statement.

The reuse inventory remains specific: `Cycles/ChowPushforward.lean`
and `Cycles/RationalChowPushforward.lean` descend pushforward along
closed immersions, not a general finite etale map. `Betti/FiniteTransfer.lean`
constructs transfer in the finite-discrete degree-zero model, not arbitrary
Betti degree for a positive-dimensional cover. SP101 now constructs
the degree-weighted raw cycle map and its explicit-compatible-grading
restriction using existing field-degree results; neither
specialized Chow pushforward is treated as the missing general Chow map.

**SP101:** `Cycles/FinitePushforward.lean` extends the existing operation on
the same `Cycles` carrier. For every integral closed support `W`, the object
`imageSubscheme f W` has exactly ideal `W.val.map f` and ambient generic
point `f(ξ_W)`; it equals `closedImageSubscheme f W` whenever the latter
applies. Finiteness of `f` makes the original `toImage` map finite and
dominant. Its actual generic pullback gives
`d_f(W)=[K(W):K(f(W))]>0`, and the map is the linear extension of
`f_*[W]=d_f(W)[f(W)]` over any semiring. Its closed-immersion specialization
and identity agree with the existing maps. `GradedFinitePushforward.lean`
restricts the same map to the existing degree submodules for supplied
`δX,δY` satisfying `δY(f(ξ_W))=δX(ξ_W)`, and proves integral/rational
coefficient compatibility. No canonical-grading theorem is hidden in that
explicit equality; the degree index is dimension, not an unproved
codimension identification.

**SP102:** `FiniteResidueField.lean` proves algebraicity of the literal
`f.residueFieldMap x` for finite `f` on arbitrary schemes. Affine coordinate
integrality, existing prime-residue algebraicity, the actual affine residue
comparisons and chart residue isomorphisms supply this adapter. No stalk
finiteness claim or new residue-field model is used.

`FiniteGrading.lean` retains both existing structural field actions and
uses `residueFieldBaseMap_comp` for the actual scalar tower. Mathlib's
transcendence-degree additivity and algebraic vanishing give equality of
the full cardinals, without a locally finite-type structural premise.
When the target structural map is locally of finite type, evaluation of
the existing `DimensionFunction.ofLocallyOfFiniteType` gives pointwise
equality; `supportDegree_imageSubscheme` then supplies SP101's `hdeg`.
The existing finite cycle pushforward thus preserves the canonical
homogeneous submodules for any semiring. No new dimension function,
pushforward wrapper, cycle carrier or global instance is introduced.
Independently chosen gradings still require explicit compatibility.

SP107 completes the finite relation-carrier step:
`f_*(div_W u)=div_{f(W)}(Norm_{K(W)/K(f(W))}u)` in the existing ambient cycles.
This is the finite specialization of [Stacks 02RT](https://stacks.math.columbia.edu/tag/02RT).
The carriers may be singular and nonnormal, so the proof uses the existing
length-order divisors. The source-stalk, residue-degree and cycle-weight
comparisons preserve all original maps; codimension is supplied by the
established finite-type dimension formula.

`PrincipalRelationData.finiteImage` constructs the target carrier and norm
function. The actual generator identity proves relation-span preservation,
which constructs `chowFinitePushforward` and `rationalChowFinitePushforward`
on the existing canonically graded quotients. The quotient maps need
Noetherian ambient schemes locally of finite type over a field, with a
finite map; they require neither ambient integrality nor dominance.
They introduce no assumed norm identity or relation-preservation package.
SP113 proves composition and identity for these same finite cycle and Chow
maps. Flat pullback/degree, the actual Betti comparisons and geometric
generation remain unfinished.

The first substantive local input is
[Stacks Lemma 10.121.8, 02MJ](https://stacks.math.columbia.edu/tag/02MJ):
for a finite extension of domains `A ⊂ B`, with `A` a one-dimensional
Noetherian local domain and fraction fields `K ⊂ L`, for `u ∈ Lˣ` the order of
`Norm_{L/K}(u)` is the sum of the orders at the maximal localizations of
`B`, weighted by residue-field degrees. The law must not require normality,
freeness or separability. The pinned Mathlib already supplies `Algebra.norm`
and its units map, but its norm-localization theorem requires freeness;
no general weighted norm–order law was found in the local API audit.
SP104 now proves the determinant comparison and
`ord_A(Norm(b)) = length_A(B/bB)`, plus the signed fraction formula and
the weighted sum of localized quotient lengths. The actual image of `B`
in `L` is proved to be a lattice and finite dimensionality over `K` is
derived. SP105 identifies those localized quotients with principal quotients
of `B`'s localizations and interprets their lengths as the existing local
orders, including the signed fraction formula. SP106 now derives the
semilocal, lying-over, residue-finiteness and compatible localization-tower
data from the finite extension, including upstairs Noetherianity and the
dimension bound. `localOrder_norm_eq_sum` proves the complete formula for
every unit of the original fraction field; its `∑ᶠ` is finite by proof.
SP107 connects this identity to the existing principal-divisor coefficients
and finite cycle pushforward, then proves quotient descent on actual carriers.

The SP102 proof uses algebraicity, not a new theorem asserting finite
dimensionality or separability of the residue extension. It does not infer
that a pointwise stalk map is module-finite or integral merely from finite
`f`. The affine integral coordinate map and its prime-residue extension
are the standard inputs reused before transport to the actual scheme map.

Keep the target obligations explicit. The graph-projector equivalence in
`TateGraphProjector.lean` uses the actual construction and detection maps.
The prescribed-cover equivalence in `GaloisHodgeTarget.lean` additionally
requires `GraphProjectorLiftFactorizationThroughFixedDeckData`; the marked
selector version in `GaloisMarkedRealization.lean` requires its named strong
replacement input. Neither follows merely from a split generic fiber.
On the class-first route, instantiate the same-cover transfer and cycle-class
square and prove `ClassDependentChowBettiGeneration` for the prescribed
classes before applying `UpstairsGeneration.lean`. These are obligations
for the existing construction, not reasons to introduce a replacement target.

For pruning, inventory transitive declaration dependencies and downstream
mathematical claims first. Mark a branch as active, supporting a stronger
endpoint, example-only, or bench candidate in the semantic-parity queue.
Do not equate absence from the minimal descent proof with redundancy;
retain the stronger marked/projector branch while it has live consumers.
SP94 performs this initial audit without moving or deleting modules.

### G2b. Geometric construction before projector selection (2026-10-13)

Keep the target arbitrary: a smooth projective complex variety \(X\), a
codimension \(p\), and a prescribed rational Hodge class \(\alpha\).
The ambient Chow realization and correspondence action stay fixed.
Investigate a uniform geometric rule producing an auxiliary cover and
actual cycles; the witness may depend on \(\alpha\). No dimension-specific
abelian construction is selected as the route.

One useful restriction follows directly from functoriality. For a Galois
cover \(f:Y\to X\), every deck transformation fixes \(f^*\alpha\). If
\(q=\sum_g c_g[g]\) and \(\rho(g)=(g^{-1})^*\), then
\[
 \rho(q)f^*\alpha=\left(\sum_g c_g\right)f^*\alpha.
\]
For an idempotent \(q\), its augmentation \(\sum_g c_g\) is zero or one.
Thus deck projectors for this cover cannot separate individual classes
within the pulled-back downstairs subspace. Under the usual pushforward
compatibilities one likewise has
\(f_*\rho(q)z=(\sum_g c_g)f_*z\).
This does not exclude correspondences outside that deck algebra or group
actions over a different auxiliary base. Marked sheet selectors remain
distinct from convolution idempotents.

The constructive obligation is still to produce \(Z_\alpha\) by geometry
and prove \(\operatorname{cl}(Z_\alpha)=f_\alpha^*\alpha\).
For a positive-degree finite cover with the required Chow--Betti
compatibilities, the output is then
\[
 z_\alpha=\frac{1}{\deg(f_\alpha)}(f_\alpha)_*Z_\alpha.
\]
See [Stacks 02RH](https://stacks.math.columbia.edu/tag/02RH) for the cycle
degree law and [0FHA](https://stacks.math.columbia.edu/tag/0FHA) for the
cohomological and cycle-class comparisons. The repo's existing SP94
theorem records this conditional descent. Choosing a representative of
the desired class as an input would not supply the construction.

Two elementary candidate checks sharpen this obligation without choosing
a dimension or a new projector:

- **Incidence families.** Let \(S\) be a smooth connected complex variety
  and \(\mathcal Z\subset S\times X\) a flat family of pure codimension-\(p\)
  closed subschemes of \(X\). Then \(\operatorname{cl}(\mathcal Z_s)\) is
  independent of \(s\). Indeed, cycle classes restrict to the fiber classes,
  and the inclusions \(X\hookrightarrow S\times X\) at two complex points
  are homotopic along a path in \(S(\mathbf C)\). Varying a point in this
  family therefore cannot account for distinct prescribed Betti classes.
  This does not exclude constructions using different components or
  rational combinations of several families.
- **Zero loci of sections.** For an algebraic rank-\(p\) bundle \(E\) on
  \(X\) and a regular section with zero locus of codimension \(p\),
  \([Z(s)]=c_p(E)\cap[X]\) in Chow, by
  [Stacks 0FA9](https://stacks.math.columbia.edu/tag/0FA9).
  Varying the regular section leaves this class fixed. Constructing a
  suitable \(E_\alpha\) would be substantive new input; Hodge type alone
  has not supplied it here. More generally, rational combinations of
  products of Chern classes of algebraic bundles give exactly the
  algebraic cycle classes; see
  [Deligne, §2(ii)](https://www.claymath.org/wp-content/uploads/2022/06/hodge.pdf).
  Merely assuming such a Chern-class expression for \(\alpha\) would
  assume the desired algebraicity.

These checks apply on a fixed smooth projective auxiliary variety as well.
They leave class-dependent covers available, but the rule selecting the
cover and its cycles must still establish the prescribed class identity.
Neither check supplies that rule or rules out a geometric construction.

There is a standard conditional boundary reduction worth keeping separate
from those construction questions. For $p\geq1$ and an auxiliary map
$f:Y\to X$ with $Y$ smooth projective, suppose $D\subset Y$
is a smooth divisor and a cycle on $U=Y\setminus D$ already represents the
restricted target, a closure has discrepancy
$\delta=f^*\alpha-\operatorname{cl}(\bar z)$ with $\delta|_U=0$.
Gysin exactness and polarizability give a Hodge lift
$\gamma\in\operatorname{Hdg}^{p-1}(D)$ with $i_*\gamma=\delta$.
An induction hypothesis for all smooth projective varieties in codimension
$p-1$ supplies a cycle $b$ representing $\gamma$, after which
$\bar z+i_*b$ has the required class. The open-locus construction and the
boundary hypotheses remain obligations; this does not make arbitrary
lower-codimension Hodge classes algebraic by standard ring algebra.
The [proof-role registry](working/0005-semantic-parity-cleanup.md#proof-role-index-core-objects-and-objects-under-investigation)
records each object, the classical sources, and the missing geometric Lean
instances. Its induction parameter is codimension, with dimension arbitrary.

SP108 implements the correction consumer in
[`Realization/Chow/BoundaryCorrection.lean`](../HodgeConjecture/Realization/Chow/BoundaryCorrection.lean).
`exists_boundary_correction` produces $b$ from an existing ambient lift;
`isAlgebraicHodgeClass_of_openRestriction` first lifts the open cycle.
`isAlgebraicHodgeClass_of_schemeOpenRestriction` specializes to the actual
rational Chow groups, proved open-restriction surjectivity, and closed
pushforward with the induced dimension function. Full Chow localization
exactness is not needed for this implication. The Betti maps, their two
cycle-class squares, the supported Hodge lift, and boundary algebraicity
remain explicit inputs. The same dimension grading $\dim Y-p$ becomes
codimension $p-1$ on a smooth divisor; no dimension is selected.

**Next input to the existing target theorem.** The boundary route feeds
`rationalHodgeConjectureAt_of_classDependentChowBettiGeneration` in
[`UpstairsGeneration.lean`](../HodgeConjecture/Realization/Chow/UpstairsGeneration.lean),
not a new Hodge target. With a fixed indexed family of geometric data and
the required boundary/transfer comparisons, its remaining construction is
\[
 \forall\alpha\in\operatorname{Hdg}^p(X),\quad
 \exists a,\ z_{U_a}\in CH^p(U_a)_{\mathbf Q},\quad
 \operatorname{cl}_{U_a}(z_{U_a})=j_a^*f_a^*\alpha.
\]
Here the admissible data must supply the smooth boundary and supported
Hodge lift, with boundary algebraicity provided by the proposed induction.
SP108 then gives an upstairs cycle, and the existing normalized descent
gives the downstairs class. Taking all upstairs Chow classes as coefficients
uses the identity recipe in the existing generation predicate; a narrower
chosen recipe additionally needs to contain the corrected cycle.
The open-cycle identity has not been proved. General geometric Betti/Gysin
and transfer comparisons also remain uninstantiated. For this investigation,
select a geometric construction and establish this identity before adding
further infrastructure. SP113's proved finite-pushforward composition is
supporting work and does not discharge the prescribed-class input.

Retain Galois closure, norms and projectors where they serve a named
geometric step. A new projector is warranted when a concrete geometric
correspondence needs a summand isolated; idempotence alone does not supply
a cycle. The general construction of \(Z_\alpha\) remains unresolved.
The correction adds no realization record or geometric coverage claim.

**SP109: a Chow-valued map from supplied cycles.**
[`MarkedCycleMap.lean`](../HodgeConjecture/Realization/Chow/MarkedCycleMap.lean)
now constructs, on any fixed Noetherian ambient scheme with dimension
grading $\delta$ and degree $n$, the map
\[
 \eta_C:E_H\longrightarrow CH_n(X)_{\mathbf Q},\qquad
 x\longmapsto\left[\sum_{s\in G/H}x(s)C_s\right].
\]
Here $C_s$ are supplied actual homogeneous cycles and $E_H$ consists of
sheet functions vanishing at the marked sheet $s_0$. Consequently
$\eta_C(q_H-1)=[C_{s_0}]-\sum_s[C_s]$, and
$\operatorname{im}\eta_C=\operatorname{span}_{\mathbf Q}\{[C_s]:s\ne s_0\}$.
The map respects the existing principal relations and commutes with actual
open restriction and finite Chow pushforward, including residue-degree
weights. No new Chow quotient or fixed dimension is introduced.

With a supplied realization $\operatorname{cl}$, its realized image is
exactly the span of $\operatorname{cl}[C_s]$ for nonmarked sheets. Thus the
existing `HodgePullbackGeneratedBy` input becomes containment in that span.
Reweighting $C_s$ to $-x(s)C_s$ expresses any residual input at the canonical
vector $q_H-1$; it does not find cycles for a prescribed class. For fixed
$C$, varying $x$ and evaluating the single canonical vector are distinct
operations. This map is linear; no multiplicative residual realization or
new correspondence action is assumed.

The remaining task is geometric selection of these cycles, possibly on an
auxiliary cover or open, with the required class identity. Sheet labels
alone give no cover or incidence family. The fixed ambient target,
codimension, realization and correspondence action stay fixed; selected
auxiliary data may vary with $\alpha$. SP109 supplies a cycle recipe for
the existing target, not a proof of its arbitrary-class generation input
or a general Betti realization.

**SP110: settled auxiliary Chow localization.** The actual integral and
rational sequences
\[
 CH_n(Z)\xrightarrow{i_*}CH_n(X)\xrightarrow{j^*}CH_n(U)\longrightarrow0,
 \qquad Z=(X\setminus U)_{\mathrm{red}},
\]
are now proved for a Noetherian ambient scheme with a supplied dimension
function. The implementation constructs the reduced boundary, identifies
the cycle kernel, extends open principal relations by closure and the
actual function-field equivalence, and descends to the existing quotients.
`ChowLocalization.ofOpenComplement` supplies the old localization interface
for these actual rational maps. Consequently, two marked Chow recipes
agreeing on the open differ by a pushed boundary class. This controls
Chow lift ambiguity; the separate cohomological correction still needs
its Betti/Gysin and boundary-Hodge inputs. See
[`ChowLocalization.lean`](../HodgeConjecture/Cycles/ChowLocalization.lean).

#### Open representative: the smooth ample boundary calculation

This is a classical mathematical check, not a new Lean construction.
Keep $Y/\mathbf C$ smooth projective of arbitrary dimension $d$, with
$1\leq p\leq d$. Fix an ample line bundle $A$, take a smooth divisor
$D\in |A^{\otimes m}|$ for sufficiently large $m>0$, and put
$U=Y\setminus D$. Write $h=c_1(A)$ and $L=h\cup-$. These are auxiliary
choices; the target variety, codimension, cycle-class map and correspondence
action remain fixed. For the auxiliary map $f:Y\to X$, write
$\beta=f^*\alpha$ for the prescribed upstairs Hodge class.

**An actual partial construction.** The open $U$ is smooth affine. If
$2p>d$, then $H^{2p}(U,\mathbf Q)=0$, so take
\[
 z_U=0\in CH^p(U)_{\mathbf Q},\qquad
 \operatorname{cl}_U(z_U)=0=j^*f^*\alpha.
\]
The vanishing follows from the affine CW-dimension bound in
[Voisin, II, Theorem 1.2](https://assets.cambridge.org/97805218/02833/sample/9780521802833ws.pdf).
This constructs the open representative in that range. Finishing upstairs
still uses the smooth-boundary Hodge lift and the codimension-$p-1$
induction hypothesis from SP108. Neither the geometric vanishing nor the
general Betti realization is currently implemented in Lean.

**What survives in the other range.** If $2p\leq d$, weak Lefschetz makes
$i^*:H^{2p-2}(Y,\mathbf Q)\to H^{2p-2}(D,\mathbf Q)$ an isomorphism.
Together with the Gysin sequence and $i_*i^*=mL$, this gives
\[
 \ker\bigl(j^*:H^{2p}(Y,\mathbf Q)\to H^{2p}(U,\mathbf Q)\bigr)
   =L H^{2p-2}(Y,\mathbf Q).
\]
Here weak Lefschetz and the cup-product identity are
[Voisin, II, Theorem 1.1 and equation (1.6)](https://assets.cambridge.org/97805218/02833/sample/9780521802833ws.pdf);
localization/Thom and Hodge compatibility are the separate cohomological
inputs discussed for SP108 above. The displayed kernel formula is the
deduction, not a claim that Chow localization proves Betti exactness.

Hard Lefschetz gives the rational decomposition
\[
 H^{2p}(Y,\mathbf Q)=P_h^{2p}(Y)\oplus L H^{2p-2}(Y,\mathbf Q),
 \qquad P_h^{2p}(Y)=\ker L^{d-2p+1}.
\]
Thus $j^*$ is injective on $P_h^{2p}(Y)$: a primitive class in its kernel
lies in both summands and is zero. For a Hodge class
$\beta=\beta_{\mathrm{prim}}+L\gamma$, the only remaining open target is
$j^*\beta_{\mathrm{prim}}$. A nonzero primitive part rules out the zero
open cycle. Hard Lefschetz is recalled in
[Deligne, §4, Example 2](https://www.claymath.org/wp-content/uploads/2022/06/hodge.pdf);
the direct-sum and injectivity conclusions here are deductions from it.
This treats all dimensions and codimensions in the stated range; it does
not choose a particular dimension or assert an algebraic primitive projector.

The kernel is unchanged as $D$ varies among smooth members of powers of
this polarization. Moreover, for a finite surjective
$f:Y\to X$ between smooth projective $d$-folds, use the pulled-back ample
class $h_Y=f^*h_X$. Positive-degree transfer makes $f^*$ injective, and
\[
 L_Y^{d-2p+1}f^*\alpha=f^*(L_X^{d-2p+1}\alpha).
\]
Consequently a nonzero $h_X$-primitive class stays nonzero and primitive
on every such cover, and survives restriction after removal of a smooth
divisor in a power of $f^*A_X$. This is a deduction using the classical
degree law and cup-product functoriality, not a new formal transfer result.
It excludes only this attempted zero-cycle construction. Other polarizations,
boundaries or genuinely nonzero open cycles require their own argument.

**Exact remaining obligation.** Construct actual algebraic cycles
$W_r\subset U$ of codimension $p$ and coefficients $q_r\in\mathbf Q$
such that $\sum_r q_r\operatorname{cl}_U[W_r]=j^*\beta_{\mathrm{prim}}$.
Naming its preimage under $\operatorname{cl}_U$, or assuming it belongs to
the span of a supplied cycle family, does not construct it.
Under SP108's comparison, Hodge-lift and boundary-algebraicity hypotheses,
an open representative exists **if and only if** the ambient Hodge class
is algebraic: SP108 proves one direction; restricting an ambient cycle
proves the other. The unrestricted construction is therefore the remaining
Hodge-algebraicity problem in this induction, not a consequence of SP110.

#### Chern-character trial within the cycle induction (SP112)

Keep the ambient target and realization fixed. On the smooth open
$U=X\setminus D$, the proposed input is a class-dependent rational
combination $\xi_\alpha$ of algebraic perfect complexes, with
\[
 z_U=\operatorname{ch}^{CH}_p(\xi_\alpha)\in CH^p(U)_{\mathbf Q},
 \qquad \operatorname{cl}_U(z_U)=\alpha|_U.
\]
Here $\operatorname{ch}^{CH}_p$ means the degree-$p$ Chern character capped
with the fundamental class. It is additive, allowing virtual objects and
rational coefficients; ordinary $c_p$ for $p>1$ is not additive. For a bounded
bundle complex its value is the alternating sum of the terms' Chern
characters, so changing only its differentials leaves this Chow class
fixed. See [Stacks 0ESY](https://stacks.math.columbia.edu/tag/0ESY).

**Extension fits the existing induction.** An algebraic bounded coherent
complex on $U$ extends to a bounded coherent complex on Noetherian $X$
by [Stacks Lemma 36.13.2](https://stacks.math.columbia.edu/tag/08EC).
Since $X$ is smooth, the extension is perfect by
[Lemma 36.11.8](https://stacks.math.columbia.edu/tag/08E0).
Extend the finitely many terms in the rational combination this way.
Their ambient Chern characters give a Chow lift $\bar z$ of $z_U$.
SP108 then corrects $\alpha-\operatorname{cl}_X(\bar z)$ using the
smooth-boundary Hodge lift and codimension-$p-1$ induction. Two such Chow
lifts differ by a pushed boundary class by SP110. The extension need not
be a vector bundle. These are classical geometric deductions; the current
Lean library does not yet construct these complexes or Chern characters.

**First candidate: bundles supplied only by a finite cover.** Let
$f:V\to U$ be finite étale of positive constant degree. Test
$f_*\mathcal O_V$, its trace-zero summand, and associated bundles from
finite-dimensional representations of a finite deck group. A finite étale
splitting cover $q:T\to U$ trivializes these bundles; for a connected base,
a Galois refinement is supplied by
[Stacks 03SF](https://stacks.math.columbia.edu/tag/03SF).
For any such bundle $E$ and $p>0$, Chern naturality gives
\[
 q^*\operatorname{ch}^{CH}_p(E)=0,
 \qquad
 (\deg q)\operatorname{ch}^{CH}_p(E)
   =q_*q^*\operatorname{ch}^{CH}_p(E)=0.
\]
The second identity is the degree law
[Stacks 02RH](https://stacks.math.columbia.edu/tag/02RH), descended to Chow;
the Chern normalization is [02UM](https://stacks.math.columbia.edu/tag/02UM).
Thus $\operatorname{ch}^{CH}_p(E)=0$ rationally. This is a deduction from
the cited facts. Varying the finite cover or its representation does not
change that conclusion. It also applies termwise to bounded complexes of
these bundles, regardless of their differentials. It does not apply to
arbitrary algebraic bundles or arbitrary idempotent matrices of functions:
their images need not be trivialized by a finite étale cover.

Consequently this candidate gives the zero open cycle and cannot represent
a nonzero $\alpha|_U$. A compactified extension can contribute boundary
classes, but its restriction remains zero. Likewise, a complex supported
entirely on $D$ contributes only a boundary correction. For such a complex,
[Stacks 0FB0](https://stacks.math.columbia.edu/tag/0FB0) supplies the localized
Chern character and its pushforward identity; localization does not create
the missing nonzero open class. The Stein holomorphic-bundle construction
in [Deligne §2(iv)](https://www.claymath.org/wp-content/uploads/2022/06/hodge.pdf)
does not supply an algebraic complex on $U$ to which the extension theorem
applies.

SP112 formalizes only the transfer cancellation in the existing
`RationalDegreeTransfer`: `pull_injective` and `pull_eq_zero_iff`, in
[`TransferProjector.lean`](../HodgeConjecture/Realization/Chow/TransferProjector.lean).
No Chern map, geometric pullback instance, new target, or source axiom is
introduced. The construction task is still to produce algebraic data with
the required nonzero open Chern character. The conditional boundary
induction remains the consumer of that construction.

#### Supported-class extraction (SP111)

The direct vanishing route asks for an algebraic $Z_\alpha\subset X$ with
$\operatorname{codim}_X Z_\alpha\geq p$ and
$\alpha\vert_{X\setminus Z_\alpha}=0$. For smooth projective $X$, the
relative cohomology sequence and the top-dimensional fundamental classes
of $Z_\alpha$ then express $\alpha$ as a rational cycle class; see
[Voisin, sections 4.1--4.2](https://webusers.imj-prg.fr/~claire.voisin/Articlesweb/JOMP_V01N01P02Paper.pdf).
Finding that support and proving vanishing remain the algebraicity problem.

[`SupportedClass.lean`](../HodgeConjecture/Realization/Chow/SupportedClass.lean)
implements the **conditional extraction**, with three separate inputs:
cohomological localization, a supported-class basis $b_k$ indexed by actual
integral supports $W_k$ of dimension degree $n$, and the fundamental-class
comparison. For a lift $\gamma$ of $\alpha$, the output is explicitly
\[
 c_\gamma=\sum_k(b.\mathrm{repr}\,\gamma)_k[W_k],\qquad
 z_\gamma=i_{*,\mathrm{cyc}}c_\gamma,\qquad
 \operatorname{cl}_X([z_\gamma])=\alpha.
\]
`Basis.constr` supplies this finite expansion without a new object type.
The actual graded closed pushforward gives $j^*z_\gamma=0$ as a cycle.
With the cycle-class/restriction square, vanishing is equivalent to
representation by a cycle on the chosen closed support.

The source may be singular, reducible or nonreduced; the Lean consumer only
requires its actual integral supports, a closed immersion, the complementary
open and a Noetherian ambient scheme. The geometric theorem producing the
basis from the codimension bound is **not implemented**, nor are general
Betti localization and the fundamental-class comparison. The supported
space and maps are explicit parameters. No boundary Hodge induction is
used once these stronger supported-basis inputs are supplied. The existing
dimension/codimension formula interprets $n$ as $\dim X-p$; no dimension
or new projector is chosen, and the ambient cycle-class map stays fixed.

### B0. Boundary-section algebra and uniform trace landing

The earlier construction checkpoint returned to the existing ideal/defect route. Keep
the candidate analyses below as optional examples, rather than selecting
PB0 or an abelian family as the next implementation. The first bounded
algebraic statement is

\[
 T\subseteq R\subseteq F=\operatorname{Frac}(T),\qquad
 T\text{ normal Noetherian},\qquad
 0\ne a\in T,\quad aR\subseteq T
 \quad\Longrightarrow\quad R=T.
\]

Multiplication by `a` embeds `R` into the Noetherian `T`-module `T`, so
`R` is finite as a module; its algebra structure gives integrality, and
normality gives equality. Multiplicative closure of `R` is essential.
The self-contained adaptation is in
[`Boundary/Normalization/BoundedOverring.lean`](../HodgeConjecture/Boundary/Normalization/BoundedOverring.lean),
under `HodgeConjecture.NormalizationInertia`:

- `subalgebra_eq_bot_of_nonzero_mul_mem_base` proves that implication.
- `subalgebra_eq_bot_of_mem_colon` applies it to an existing submodule
  `M` with `0 != d in T`, `d M <= T`, and a nonzero scalar in
  `M.colon R.toSubmodule`: `s R <= M` gives `d s R <= T`.
- `colon_eq_bot_of_subalgebra_ne_bot` proves that this same transporter
  ideal is zero when `R` is a proper overring and `M` has that uniform
  denominator.

Lean's `R = bottom` means the base algebra inside `F`, not the zero ring.
Use the existing `Submodule.colon`; no second transporter object or
geometric input axiom is introduced. B0's generic algebra checkpoint is
proved: the full build and six focused regressions pass, and an enforced
allowlist checks that the three theorems use only `propext`,
`Classical.choice` and `Quot.sound`.

The actual boundary-section algebra is constructed in B1 below. B2 constructs
the genuine trace dual `T^vee_B`, with a uniform denominator
`d T^vee_B <= T`. The geometric step is then to prove
`s R_I <= T^vee_B` for every section, with `s != 0`;
membership for finitely many secant coefficients does not suffice.
B3 below constructs the boundary pole witness at a removed height-one
prime and the implication from uniform landing to the existing
`ConjugateBoundarySeparation` condition. Neither a trace-dual bound nor
normality alone proves that uniform landing. B4a adds the direct alternative
of constructing fixed--moving regular pairs; it does not establish landing.
These are boundary/cover obligations; they do not assert
convolution-defect vanishing or construct representatives of prescribed
Hodge classes. The Chow--Betti target and its class-generation obligation
remain unchanged.

### B1. Actual sections in the specified fraction field

Proved as A11ax / SP65: the full build, sixteen focused regressions and
standard-axiom allowlist for all twenty-one declarations pass. For a domain
`T` and a specified fraction field `F`,
[`AffineSections.lean`](../HodgeConjecture/Boundary/Normalization/AffineSections.lean)
constructs
\[
 \eta_V:\Gamma(V,\mathcal O)\hookrightarrow F,
 \qquad R_V=\operatorname{im}(\eta_V)
 \qquad(\varnothing\ne V\subseteq\operatorname{Spec}T).
\]
`affineSectionsToFractionField` composes Mathlib's actual generic germ
with the canonical fraction-field algebra equivalence; its compatibility
with the existing `T`-action on sections makes it an `AlgHom`.
`affineSectionsToFractionField_injective` proves injectivity, and
`affineSectionsEquivSubalgebra` identifies the actual section ring with
its range `affineSectionSubalgebra`. The map respects constants and
restriction. `affineSectionSubalgebra_anti` proves that a smaller
nonempty open `W <= V` has a larger section subalgebra `R_V <= R_W`
in the common field;
`affineSectionSubalgebra_top` identifies the full-open image with the
base subalgebra. No normality or Noetherianity is required, and no second
function field, global section-algebra instance or comparison premise is
introduced.

[`BoundarySections.lean`](../HodgeConjecture/Boundary/Normalization/BoundarySections.lean)
specializes this map to the existing `NormalizedCover C`,
\[
 T=\widetilde B_N,\qquad
 U_I=\operatorname{Spec}T\setminus V(J_{\mathrm{fm}}(I)),
 \qquad \eta_I:\Gamma(U_I,\mathcal O)\hookrightarrow N,
 \qquad R_I=\operatorname{im}(\eta_I).
\]
Here `J_fm(I)` is the existing `fixedMovingBoundaryIdeal C I`, not a new
ideal. `normalization_isFractionRing` proves that the existing `N` is the
fraction field of `T`. For `I != bottom`, `fixedLocusIdeal_ne_bot` derives
nonzero fixed-locus ideal from faithfulness on that fraction field, and
`fixedMovingBoundaryOpen_nonempty` proves the complement nonempty.
`boundarySectionsToNormalClosure`, its injectivity theorem,
`boundarySectionSubalgebra` and `boundarySectionsEquivSubalgebra` provide
the actual specialization. Use `R_I.toSubmodule` for the underlying
module rather than defining another section carrier. No separation,
uniform trace landing or boundary-pole hypothesis is needed for this map.

The section algebra constructed in B1 is the actual algebra used by B2's
conditional application of B0; the section embedding alone does not assert
its equality with the base.

### B2. Genuine trace dual and a uniform denominator

Proved as A11ay / SP66: the full build, fourteen focused regressions and
enforced standard-axiom checks for all eleven new declarations pass. For
`K = Frac(B)`, a finite separable extension `N/K`, and the integral closure
`T` of `B` in `N` with `Frac(T) = N`, use the existing Mathlib submodule
\[
 T^\vee_B
 =\{z\in N:\operatorname{Tr}_{N/K}(zt)\in B\text{ for every }t\in T\}
 =\operatorname{traceDual}_{B,K}(T).
\]
In Lean this is `Submodule.traceDual B K (1 : Submodule T N)`, not a
second trace-integrality module. Its membership uses the image of `B` in
`K`; it does not silently replace `B` by its normalization.
The generic results are in
[`TraceDualBound.lean`](../HodgeConjecture/Boundary/Normalization/TraceDualBound.lean):
`mem_traceDual_unit_iff`, `traceDual_unit_le_span_traceDual` and
`exists_nonzero_traceDual_unit_denominator`.

An integral `K`-basis of `N` has a trace-dual basis by separability. The
trace-integrality condition puts every element of `T^vee_B` in the finite
`T`-span of that dual basis. Clearing its finitely many denominators in
`Frac(T)` yields one element `0 != d in T` such that
\[
 dT^\vee_B\subseteq T.
\]
This bounds the entire trace dual, not only a specified coefficient family.
The argument assumes neither Noetherianity nor normality of `B`, and it
does not assume that the normalization is free as a `B`-module.

For the existing `NormalizedCover C`, take `T = tilde B_N` and use the
existing normal closure's finite extension. From `Algebra.IsSeparable K L`,
`C.normalClosure.isSeparable` supplies separability of `N/K` directly. The alias
`normalizationTraceDual C` denotes precisely this same Mathlib submodule
`T^vee_B`. The existing fraction-field comparison supplies `Frac(T) = N`;
no extra field, transporter or geometric-input package is introduced.
The specialization is
[`NormalizationTraceBound.lean`](../HodgeConjecture/Boundary/Normalization/NormalizationTraceBound.lean),
with denominator theorem `exists_nonzero_normalizationTraceDual_denominator`.

Under the additional `[IsNoetherianRing B]` hypothesis, the supplied finite
normalization model makes `T` Noetherian, and `T` is integrally closed in
`N`. B0 therefore applies to B1's actual boundary algebra:
\[
 0\ne s\in(T^\vee_B:R_I)\Longrightarrow R_I=T,
 \qquad R_I\ne T\Longrightarrow(T^\vee_B:R_I)=0.
\]
Here `(T^vee_B:R_I)` remains the existing
`Submodule.colon` of the trace dual and `R_I.toSubmodule`.
The consumers are `boundarySectionSubalgebra_eq_bot_of_mem_traceDual_colon`,
`boundarySectionSubalgebra_eq_bot_of_trace_landing` and
`normalizationTraceDual_colon_eq_bot_of_boundarySectionSubalgebra_ne_bot`;
the middle formulation quantifies the actual `BoundarySectionRing C I`.

The two displayed consequences do not assert a nonzero transporter exists.
B3 supplies the pole witness and separation comparison; B4 remains the
independent geometric uniform-landing obligation.

### B3. Actual boundary poles and the separation criterion

Proved as A11az / SP67: the full build, twelve focused regressions and
enforced standard-axiom checks for all nine new declarations pass, together
with the appended umbrella-export checks, fresh unchanged dependency audit
and 69-page single-manuscript checks. The generic results are in
[`SectionLocalization.lean`](../HodgeConjecture/Boundary/Normalization/SectionLocalization.lean)
and
[`HeightOneBoundaryPole.lean`](../HodgeConjecture/Boundary/Normalization/HeightOneBoundaryPole.lean).
`mem_affineSectionSubalgebra_of_localFractions` glues compatible local
fraction presentations into a genuine section with the prescribed image
under `eta_V`. `mem_affineSectionSubalgebra_of_ideal_pow_mul` applies this
to a rational function `z` satisfying `J^n z <= T` on a nonempty
`V` contained in `D(J)`.

For a Noetherian domain `T`, a nonzero ideal `J` and a height-one prime
`p` containing it, `exists_heightOne_boundary_denominator` constructs
\[
 0\ne f\in J,\qquad t\notin\mathfrak p,\qquad
 tJ^n\subseteq(f).
\]
In the one-dimensional local domain `T_p`, every nonzero prime is maximal,
so the localized `J` lies in the radical of `(f)`. Finite generation
supplies a power containment and then one denominator `t` outside `p`.
Consequently `z=t/f` is an actual section on `V`; if `z` were in `T`,
then `t` would lie in `p`. This proves
`affineSectionSubalgebra_ne_bot_of_heightOne`, with no normality, trace
condition or independently supplied pole. The pinned Mathlib proof uses
the dimension bound and prime-ideal radical description directly.

[`BoundaryPole.lean`](../HodgeConjecture/Boundary/Normalization/BoundaryPole.lean)
specializes to the existing `J_fm(I)`, `U_I`, `eta_I` and `R_I`.
Noetherian `B` and `C`'s supplied finite normalization model imply
Noetherianity of `T`. For each nontrivial `I`,
`boundarySectionSubalgebra_ne_bot_of_heightOne` gives
\[
 J_{\mathrm{fm}}(I)\subseteq\mathfrak p,\quad
 \operatorname{ht}(\mathfrak p)=1
 \quad\Longrightarrow\quad R_I\ne T.
\]
`conjugateBoundarySeparation_of_boundarySectionSubalgebra_eq_bot` therefore
derives separation whenever all these actual section algebras equal the
base. These two results need no perfect-field hypothesis.

At such a height-one boundary prime, with separable `L/K`,
`boundarySection_tracePoleWitness` applies B2 to obtain, for every
`s != 0`, an actual section whose image multiplied by `s` is outside
`T^vee_B`. `normalizationTraceDual_colon_eq_bot_of_heightOne`
expresses the same obstruction through the existing colon. Finally,
`conjugateBoundarySeparation_of_traceLanding` proves
\[
 \bigl(\forall I\ne 1,\ \exists s\in T\setminus\{0\},\quad
 sR_I\subseteq T^\vee_B\bigr)
 \quad\Longrightarrow\quad
 \operatorname{ConjugateBoundarySeparation}(C).
\]
The formal premise quantifies every actual `BoundarySectionRing C I`
element. No candidate ideal, replacement carrier or additional pole
hypothesis is added.

### B4. Independent geometric uniform landing

One remaining route is to establish the premise of that last implication
from identified geometric properties: for each nontrivial
`I`, construct a nonzero `s` and prove `s eta_I(z)` belongs to `T^vee_B`
for **every** actual boundary section `z`. A finite coefficient denominator
does not control the full section algebra. Naming a candidate ideal proves
neither its nonvanishing nor its containment in `(T^vee_B:R_I)`.
Any proposed geometric condition must be justified independently of the
desired separation conclusion. The pole construction proves the obstruction
when a height-one prime is removed; it does not assert landing universally.
This is a boundary/cover obligation, separate from Chow--Betti
class generation or convolution-defect vanishing.

### B4a. Fixed--moving regular pairs

A11ba / SP68 provides a proved direct sufficient condition for separation.
The full build, ten focused regressions and three enforced standard-axiom
checks pass. The preceding boundary-pole suite was freshly rerun after
the refactor: its twelve examples and nine-declaration allowlist pass.
The appended umbrella-export checks, fresh unchanged dependency audit,
independent Lean--TeX review and 70-page single-PDF checks pass. The full
historical verification inventory was not rerun. The prescribed-element refinement
`exists_heightOne_boundary_denominator_of_ne_zero` in
[`HeightOneBoundaryPole.lean`](../HodgeConjecture/Boundary/Normalization/HeightOneBoundaryPole.lean)
starts with any chosen `f != 0`, with no `f in J` premise, keeping the conclusion
`t` outside `p` and `t J^n <= (f)` for a height-one `p` containing `J`.
The previous existential theorem remains a wrapper with the same statement.

In [`RegularPairBoundary.lean`](../HodgeConjecture/Boundary/Normalization/RegularPairBoundary.lean),
`not_le_heightOne_of_regularPair` assumes a Noetherian domain `T`,
`f,g in J`, `f != 0`, and
`IsSMulRegular (T / Ideal.span {f}) g`. This is exactly injectivity of
multiplication by `g` on `T/(f)`. The denominator construction would give
`t g^n in (f)` at a containing height-one prime; injectivity of multiplication
by `g^n` forces `t in (f)`, contradicting `t` outside that prime. Thus
\[
 0\ne f\in J,\quad g\in J,\quad
 g:T/(f)\longrightarrow T/(f)\text{ injective}
 \quad\Longrightarrow\quad
 J\not\subseteq\mathfrak p\quad(\operatorname{ht}\mathfrak p=1).
\]
The criterion permits `(f,g)=T`, including a unit `f`; it is not the full
regular-sequence convention that additionally requires a nonzero final
quotient. No normality, perfect field, trace dual, or supplied section
landing is a hypothesis of this generic argument.

Specialize to the existing normalization `T=tilde B_N` and choose
\[
 0\ne f_I\in J_{\mathrm{fix}}(I),\qquad
 g_I\in J_{\mathrm{mov}}(I),\qquad
 g_I:T/(f_I)\longrightarrow T/(f_I)\text{ injective},
\]
where `J_fix(I)` and `J_mov(I)` are the existing fixed-locus and
moving-boundary summands of `J_fm(I)`, respectively. In Lean these are
`fixedLocusIdeal I` and
`movingBoundaryIdeal (pulledBackConjugateBoundaryIdeal C) I`.
`conjugateBoundarySeparation_of_fixedMoving_regularPairs` consumes these
explicit witnesses for every nontrivial `I`. Noetherian `B` and the
supplied finite normalization model give Noetherian `T`; perfectness and
trace data are not required. The notation `f_I,g_I` is for local witnesses,
not a new canonical pair, ideal, input package or projector.

The separated-summand condition is sufficient, not an equivalent or
necessary reformulation of the generic ideal criterion. For arbitrary
algebraic ideals it can fail when the moving summand is zero and the
proper fixed summand already has codimension at least two; no realization
of that example by an actual normalized cover is asserted. The generic
theorem also accepts both elements in `J_fm(I)` without requiring one
from each summand.

### B4b. Geometry-input audit and algebra controls

SP69 records the [geometric-pair input audit](working/0018-geometric-pair-input-audit.md)
before adding another conditional consumer. No instantiated
`NormalizedCover` was found in the active library. Its supplied fields
give normal-closure data, finite normalization models and a marked open
immersion. They do not give full visibility or a compatible regular
moving element. This distinction is substantive: in characteristic zero,
the degree-two model `x=t^2` with visible open `D(t)` has an etale visible
map but `J_fix=J_mov=J_fm=(t)`, leaving a height-one boundary. This is an
audited mathematical example, not a Lean-formalized normalization instance.

The research-only
[`RegularPairGeometryControls.lean`](RegularPairGeometryControls.lean)
tests the first-element choice in `Q[y][x]`. With `A=(x), M=(y)`,
`f=x,g=y` works. With the same ideals, `f=xy` leaves no regular `g in M`:
the nonzero class of `x` modulo `xy` is killed by every multiple of `y`.
The generic domain obstruction uses `a != 0`, a nonunit `b`, and
`g in (b)` modulo `ab`. All eight named diagnostics and their enforced
standard-axiom audits pass without warnings, as does the full library
build with only its two existing Challenge placeholder warnings. These
controls do not identify `A,M` with the fixed/moving ideals of any cover.
The unchanged historical inventory was not rerun; the unchanged
manuscript/PDF was not rebuilt for this research checkpoint.

Associated-prime avoidance is the relevant source/API analysis for a
chosen `f`: in a Noetherian ring, seek an element of the moving ideal
outside the finite union of associated primes of `T/(f)`. This criterion
does not prove that the geometric moving ideal avoids those primes, nor
that an arbitrary nonzero `f` will work. No general avoidance theorem is
newly formalized by SP69; exact sources are in the
[source ledger](SOURCE_LEDGER.md#geometric-input-audit-and-algebra-controls-sp69-2026-09-18).

At SP69 the choice between full-visible finite etale geometry and a
genuinely nonempty-boundary construction was unresolved. The user has
now selected the first branch; SP69 itself changed research records only,
not the active library, manuscript or PDF.

### B4c. Finite affine models and full-visible separation

SP70 implements the selected affine bridge. Start with actual finite
normal algebras and compatible marked fraction fields, including supplied
`NormalClosureData`. Prove that the canonical normalization map is an
equivalence, transport finiteness and etaleness, and construct the existing
`NormalizedCover` with the entire intermediate normalization visible.
This supplies an affine constructor, rather than only a consumer of
assumed normalized-cover data. The constructor is
`normalizedCoverOfFiniteNormalAffineModels` in
[`FiniteAffineCover.lean`](../HodgeConjecture/Boundary/Normalization/FiniteAffineCover.lean).
Its finite normal `A,S` hypotheses suffice without etaleness;
`normalizedCoordinateRing_etale` separately transports etaleness when
given for the affine algebra.

For a surjective visible open, every conjugate boundary is empty. Without
perfectness or separability, the existing core-free sheet action ensures a moved sheet
for each nontrivial subgroup, giving `J_mov(I)=J_fm(I)=top`. Boundary
separation follows directly, without a regular pair, Noetherian base or
uniform-landing hypothesis, through
`conjugateBoundarySeparation_of_surjective` in
[`FullVisibleBoundary.lean`](../HodgeConjecture/Boundary/Normalization/FullVisibleBoundary.lean).
The direct consumer
`conjugateBoundarySeparation_normalizedCoverOfFiniteNormalAffineModels`
applies this to the constructed affine cover.
The full build, twenty focused regressions, enforced standard-axiom
audits of all seventeen new declarations and the fresh unchanged
dependency audit pass. The centralized inventory now records 798 checks,
565 examples and 690 reports after appending seventeen checks and
reports; its unchanged historical prefix was not rerun in full.

SP70 does not construct a global finite etale cover or Galois refinement,
prove a general etale-to-normality theorem, or supply Chow--Betti classes.
The main smooth-projective target is unchanged. Its two manuscript
propositions have the exact affine/full-visible hypotheses; the 71-page
PDF build, warning scan, visual checks and independent Lean--TeX review
pass. B4d below derives the affine data from a supplied finite morphism.

### B4d. Actual finite-morphism affine charts

SP71 starts with a finite scheme morphism `p:Y -> X` and affine open `U`
of `X`. Use its whole inverse image and actual rings
`B_U=Gamma(X,U)`, `A_U=Gamma(Y,p^-1 U)`, with the scalar map `p.app U`.
`finiteAffinePreimage_moduleFinite` proves the finite algebra, and
`finiteAffinePreimage_etale` derives etaleness from `Etale p`.
Neither requires integrality, nonemptiness or normality. The underlying
general smooth/etale affine-chart results are proved in
[`AffineEtaleAlgebra.lean`](../HodgeConjecture/Boundary/Normalization/AffineEtaleAlgebra.lean).

For integral `Y` and nonempty inverse image, explicit integral closedness
of the actual stalks gives normality of `A_U` through
`affineSections_isIntegrallyClosed_of_stalks` in
[`AffineNormality.lean`](../HodgeConjecture/Boundary/Normalization/AffineNormality.lean).
The existing `Y.functionField` is its fraction field, so
`finiteAffinePreimageNormalizationIso` in
[`FiniteAffineChart.lean`](../HodgeConjecture/Boundary/Normalization/FiniteAffineChart.lean)
identifies the actual open subscheme with the normalization. Its hom is
the canonical affine presentation followed by SP70's existing map, and
`finiteAffinePreimageNormalizationIso_hom_comp_toBase` proves equality
of the structural maps all the way to the original `X`. The normalization
is the integral closure over the image of the actual `B_U` scalar map;
injectivity is not assumed. It is finite and is etale whenever `p` is
etale. The full build, eighteen focused regressions and eleven enforced
standard-axiom audits pass. The SP70 suite was freshly rerun with twenty
regressions and seventeen audits, and the unchanged dependency audit
passes six endpoint contracts and two support reports. The central
inventory has 809 checks, 565 examples and 701 reports after appending
eleven checks and reports; the unchanged historical prefix was not
rerun in full.

The remaining geometric input is normality of stalks from the intended
smooth geometry, together with an actual global Galois refinement.
B4e--B4g below supply the actual finite generic extension and its marked
normal-closure field data. Deriving normal stalks from smoothness
remains a larger foundational task. Agreement over the
base on one chart is not yet a gluing theorem. No new cover package or
function field replaces the existing objects. The target and separate
Chow--Betti generation obligation are unchanged; the manuscript gives
the chart proposition with these exact hypotheses. Its 72-page PDF build,
warning scan, visual checks and independent Lean--TeX review pass.

### B4e. The actual dominant function-field map and finite extension

SP72 constructs `functionFieldMapOfDominant` in
[`Cycles/FunctionFieldMap.lean`](../HodgeConjecture/Cycles/FunctionFieldMap.lean).
For a dominant morphism `p:Y -> X` of integral schemes, the map
`kappa_p:K(X) -> K(Y)` is the actual generic-stalk map. It is injective,
commutes with the actual section germs on every nonempty base open,
respects identity and contravariant composition, and agrees with the
existing open-immersion isomorphism. The preceding nonempty-preimage
lemma uses only dominance; generic-point preservation uses irreducibility.

[`FiniteFunctionField.lean`](../HodgeConjecture/Boundary/Normalization/FiniteFunctionField.lean)
derives the scalar tower on every nonempty open from the same germ square.
For finite `p`, the actual finite whole-inverse-image section algebra
localizes to give `FiniteDimensional K(X) K(Y)` for this exact map.
`functionFieldMapOfDominant_finiteDimensional` selects a nonempty affine
chart internally. No normality, etaleness, Noetherianity or independent
field-extension hypothesis is required. The full build, eighteen focused
regressions and eleven enforced standard-axiom audits pass. The fresh
SP71 rerun passes eighteen regressions and eleven audits; the fresh
unchanged dependency audit passes six endpoint contracts and two support
reports. The central inventory has 820 checks, 565 examples and 712
reports after appending eleven checks and reports; its historical prefix
is unchanged and was not rerun in full.

The finite-dimensional theorem alone does not give separability; B4f
below supplies it from scheme formal unramifiedness. Actual
global finite etale Galois refinement, normal stalks from smoothness and
gluing remain separate. This field bridge supplies no new field carrier,
cover package or Chow--Betti class-generation conclusion. The manuscript
states the same generic map, germ square and finite-dimensionality.
Its 72-page PDF build, warning scan, visual checks and independent
core/manuscript review pass.

### B4f. Separability from actual scheme formal unramifiedness

SP73 implements the inspected localization route in
[`SeparableFunctionField.lean`](../HodgeConjecture/Boundary/Normalization/SeparableFunctionField.lean).
For a dominant affine formally unramified morphism `p:Y -> X` of integral
schemes, `functionFieldMapOfDominant_formallyUnramified_of_affine`
proves formal unramifiedness of the existing `kappa_p` algebra using a
nonempty affine chart. `functionFieldMapOfDominant_formallyUnramified`
chooses that chart internally; finiteness is not needed for either result.

For `B=B_U`, `A=A_U`, `K=K(X)` and `L=K(Y)`, the actual section algebra
`B -> A` is formally unramified. Localizing gives formal unramifiedness
of `A -> L`; composition and `of_comp` through the proved scalar tower
`B -> K -> L` give the property over `K`. If `p` is finite, SP72 supplies
finite-dimensionality and essential finite type, and
`functionFieldMapOfDominant_isSeparable` applies Mathlib's field theorem.
Finite etale morphisms supply the scheme formal-unramifiedness hypothesis
automatically. No normality, perfectness, characteristic zero or
Noetherianity is assumed. The full build, sixteen focused regressions
and three enforced standard-axiom audits pass. The fresh SP72 rerun
passes eighteen regressions and eleven audits; the fresh unchanged
dependency audit passes six endpoint contracts and two support reports.
The central inventory has 823 checks, 565 examples and 715 reports,
with three checks and reports appended; its historical prefix is
unchanged and was not rerun in full.

SP74 below constructs marked normal-closure field data from this actual
finite extension; SP75 then generalizes the downstream hypotheses.
Global finite etale Galois refinement,
normal stalks from smooth geometry, gluing and Chow--Betti generation
remain separate; no field carrier, map or cover package is replaced.
The 73-page PDF build, warning scan and visual checks pass.

### B4g. Construct the marked normal closure and its Galois structure

SP74 constructs the existing datum in
[`NormalClosureConstruction.lean`](../HodgeConjecture/Boundary/Normalization/NormalClosureConstruction.lean).
`NormalClosureData.ofAlgebraicClosure K L` needs only a finite field
extension. It uses the existing intermediate field
`N=IntermediateField.normalClosure K L (AlgebraicClosure L)` and marks
the canonical `L` inclusion. `ofAlgebraicClosure_embedding_apply` proves
that this is the original embedding when viewed in the ambient algebraic
closure. No parallel datum or carrier alias is introduced.

For any supplied `D : NormalClosureData K L N`, `D.isSeparable` derives
separability of `N/K` from `Algebra.IsSeparable K L`, and
`D.isGalois_of_isSeparable` combines that with normality. Neither requires
`PerfectField K`. In
[`FunctionFieldNormalClosure.lean`](../HodgeConjecture/Boundary/Normalization/FunctionFieldNormalClosure.lean),
`functionFieldNormalClosureData` applies the construction to the actual
finite generic-stalk extension. Its embedding formula preserves the
canonical upstairs-field marking; `functionFieldNormalClosure_isGalois`
uses SP73 under scheme formal unramifiedness. Finite etale morphisms
therefore qualify. The full build, twenty-two focused regressions and
seven enforced standard-axiom audits pass. The fresh SP73 rerun passes
sixteen regressions and three audits; the fresh unchanged dependency
audit passes six endpoint contracts and two support reports. The central
inventory has 830 checks, 565 examples and 722 reports, with seven checks
and reports appended; its historical prefix is unchanged and was not
rerun in full.

SP74 leaves the existing consumer signatures unchanged; SP75 below
connects these extension-specific Galois results and removes unnecessary
perfectness assumptions. A scheme-level Galois refinement, normal stalks from smoothness,
normalization gluing and Chow--Betti generation remain separate.

The SP74 audit distinguished extension-separability hypotheses from
possible complete removal in core-freeness. B4h records the implemented
refactor; no such signature changes belonged to SP74 itself.
The 74-page PDF build, warning scan, visual checks and independent
core/scheme/manuscript review pass.

### B4h. Consume local separability and remove unnecessary hypotheses

SP75 generalizes 26 existing signatures, without introducing library declarations
or parallel interfaces. Fourteen fixed-field, invariant-ring,
selector/tensor and trace/pole results now state
`[Algebra.IsSeparable K L]` explicitly. The trace denominator obtains
separability of `N/K` directly from the normal-closure datum.
Core-freeness needs neither separability nor perfectness; eleven
full-visible, inertia, sheet-extension and projector-extension consumers
therefore lose their perfect-field binders with no replacement.
Their other geometric hypotheses remain unchanged.

`NormalClosureData.isSeparable` and `.isGalois_of_isSeparable` move into
`NormalClosure.lean` under the same names. The existing `.isGalois`
retains `[PerfectField K]` as the sole compatibility wrapper, deriving
separability of `L/K` through its existing finite-dimensional field data
and delegating to the extension-specific theorem. No new carrier,
normal-closure package, map, projector or source axiom is introduced.
The new consumer suite passes 24 regressions and 29 enforced
standard-axiom audits; the updated trace and pole suites pass 14/11
and 12/9. Fresh SP74 and finite-affine-cover reruns pass 22/7 and
20/17. The central inventory has 859 checks, 565 examples and 751
reports after appending 29 checks and reports; its historical prefix
is unchanged and was not rerun in full. The 74-page PDF (785575 bytes)
passes its build, warning scan and visual checks, and independent
Lean--TeX review passes. The full build passes (3179 jobs; only the two
existing Challenge placeholder warnings). The fresh unchanged dependency
audit passes six endpoint contracts and two support reports.

The finite-normalization step identified at SP75 is implemented in B4i;
the preceding validation figures retain their original SP75 scope.

### B4i. Construct the finite normal-closure model and actual affine cover

SP76's `FiniteNormalClosure.lean` first proves
`normalizedCoordinateRing_finite_of_isSeparable` by applying Mathlib's
`IsIntegralClosure.finite`: a normal Noetherian domain, its fraction field,
compatible scalar towers and a finite separable extension suffice. No
dimension-one, Dedekind or perfect-field hypothesis is used.
`normalClosureNormalizationRing_finite` specializes this to the existing
marked normal closure, using `D.finiteNormal` and `D.isSeparable`.

`normalizedCoverOfFiniteNormalAffineModel` consequently needs only one
finite normal intermediate algebra `A`, not a separately supplied second
finite normal algebra `S`. Its visible map is the existing
`intermediateToNormalization`; the corresponding separation theorem
uses that map's surjectivity and the full-visible boundary result.

For an actual finite dominant formally unramified morphism `p:Y -> X`
of integral schemes and nonempty affine `U`,
`functionFieldNormalClosure_normalization_finite` proves finiteness of
the normalization in the constructed normal closure of `K(Y)/K(X)`.
It assumes `IsIntegrallyClosed Γ(X,U)` and `IsNoetherianRing Γ(X,U)`.
With explicit normal stalks on `V=p⁻¹U`,
`finiteAffinePreimageNormalizedCover` builds the existing cover with
visible scheme `V.toScheme`, map
`(finiteAffinePreimageNormalizationIso p U hU hNormal).hom`, and datum
`functionFieldNormalClosureData p`.
`conjugateBoundarySeparation_finiteAffinePreimageNormalizedCover` then
proves separation. The scalar maps are the existing generic germs and
`kappa_p`; neither the fields nor their marking are replaced. Finite
etale morphisms supply the formal-unramifiedness premise. No new carrier,
cover package or source axiom is introduced. The full build passes
(3180 jobs; only the two existing Challenge placeholder warnings).
The new suite passes 23 examples and seven enforced standard-three
axiom audits; fresh consumer, affine-chart and normal-closure reruns
pass 24/29, 18/11 and 22/7. The central inventory has 866 checks,
565 examples and 758 reports after appending seven checks and reports;
its historical prefix is unchanged and was not rerun in full. The
74-page PDF (788608 bytes) passes its build, warning scan and visual
checks; independent code and Lean--TeX reviews pass. The fresh unchanged
dependency audit passes six endpoint contracts and two support reports.

The subsequent tensor construction in B4j--B4m addresses the specific
normal-closure normalization `T=IntCl_B(N)` from the actual finite etale
algebra `A/B`. B4m proves its integral factor and whole-ring
finite-etale structure by a trace section; the checkpoint is validated.
Finiteness and full-visible separation alone do not imply etaleness.
SP81 in B4n implements the actual affine cover and finite-etale morphisms,
with validation complete. Localization/overlap compatibility, cocycles,
gluing and the global Galois action remain separate obligations. The
SP76 interfaces retain explicit base normality/Noetherianity and upstairs
normal stalks; deriving the stalk inputs from smooth geometry and proving
Chow--Betti generation remain separate tasks.

### B4j. Construct the finite tensor source and its marked evaluations

SP77 works with the existing finite-index tensor product and existing
marked normal closure. Put `Σ=Hom_K(L,N)`,
`P_K=⊗_{Σ,K} L` and `P_B=⊗_{Σ,B} IntCl_B(L)`.
`FiniteTensorProduct.lean` proves finiteness and etaleness of finite tensor
products from the respective properties of their factors, by finite-index
induction and existing binary tensor APIs. Empty, singleton and reindexed
products are included; no new tensor carrier is introduced.

`NormalClosureTensor.lean` constructs the multiplication evaluation
`ev_K:P_K -> N`. Each tensor factor evaluates by its corresponding
embedding. The range is an intermediate field because `N/K` is algebraic;
it contains every conjugate of `L`, so the given normal-closure property
proves that it is all of `N`. Thus `m=ker(ev_K)` is maximal and
`P_K/m ≃_K N`, with the quotient comparison commuting on every
representative. Neither separability nor an independent surjectivity
hypothesis is required.

`NormalizationTensor.lean` restricts those same embeddings to the existing
integral closures and constructs `ev_B:P_B -> IntCl_B(N)`. Its factor map
is exactly `normalizationMap N (σ.restrictScalars B)`. Including the value
of an integral pure tensor into `N` gives the value of the corresponding
field pure tensor under `ev_K`. This is a proved formula for the actual
maps, not a supplied commuting-square assumption. An actual finite normal
intermediate affine algebra `A` with fraction field `L` supplies finiteness
of `P_B`; if `A/B` is etale, it also supplies etaleness of `P_B`, using the
existing normalization equivalence. The two source-property theorems omit
the four unused base/target scalar assumptions; the evaluation maps retain
their needed compatible scalar towers. All 17 new APIs compile. The
central inventory is 883 checks, 565 examples and 775 reports after
appending 17 checks and reports; its historical prefix is unchanged and
was not rerun in full. The 76-page PDF (805454 bytes) passes its build,
warning scan and visual checks; independent code and Lean--TeX review pass.
The full build passes (3187 jobs; only the two existing Challenge
placeholder warnings). The new suite passes 28 examples and 17 enforced
standard-three axiom audits without warnings. Fresh SP76 and SP74 reruns
pass 23/7 and 22/7, respectively: 73 examples and 31 audits in these three
suites. The fresh unchanged dependency audit passes six primary endpoint
contracts and two support reports.

SP78 in B4k below constructs the canonical base-change comparison and
full evaluator square left open here; the preceding validation figures
retain their SP77 scope. SP79 in B4l constructs the selected generic
factor and canonical idempotent under separability. SP80 in B4m proves
the actual integral factor and whole-ring etaleness through a trace
section; the checkpoint is validated. The integral selector, evaluation
surjectivity and quotient comparison are constructed, not additional
hypotheses. SP81 in B4n implements the actual affine cover and morphisms,
with validation complete. Localization/overlap compatibility, cocycles,
gluing and the global Galois action remain
subsequent steps. The independent Chow--Betti generation obligation is
unchanged.

### B4k. Identify the tensor base change and full evaluator square

SP78's `PiTensorBaseChange.lean` constructs finite-index tensor base change
and factorwise algebra congruence, with exact factor/pure-tensor formulas.
The underlying tensor carriers are unchanged, including the empty-index
case of the generic base-change theorem.

`NormalizationBaseChange.lean` first constructs
`β_L:K⊗_B IntCl_B(L) ≃_K L`, sending `k⊗x` to `algebraMap K L k * x`.
It uses the specified fraction field, compatible scalar towers and
algebraicity of `L/K`; it needs neither normality nor Noetherianity of
`B`, separability or finite degree. Localization of integral closure and
the actual localization pushout supply this equivalence.

For the existing marked normal closure, finite-index tensor base change
followed by the factorwise `β_L` comparison constructs
`β_Σ:K⊗_B P_B ≃_K P_K`. The full compatibility is
`ev_K∘β_Σ=β_N∘(1_K⊗ev_B)` as algebra homomorphisms, where `β_N` is
the same one-factor construction for `N`. Thus both routes use the
original integral evaluation and marked field evaluation, not separately
chosen maps. The three common evaluation helpers move unchanged into
`FiniteTensorProduct.lean`; their public names are preserved and no
parallel evaluator or source axiom is added. The central inventory is 896
checks, 565 examples and 788 reports; its historical prefix is unchanged
and was not rerun in full. The 76-page PDF (812185 bytes) passes its build,
warning scan and visual checks. Both new leaves compile without warnings.
The focused suite passes 25 examples and 13 enforced standard-three axiom
audits, including three actual function-field cases. The full build passes
(3189 jobs; only the two existing Challenge placeholder warnings).
Fresh SP77, SP76 and SP74 reruns pass 28/17, 23/7 and 22/7, respectively:
98 examples and 44 enforced axiom audits across the four suites. The fresh
unchanged dependency audit passes six primary endpoint contracts and two
support reports.

SP79 in B4l supplies the separable generic direct-factor/idempotent
construction. SP80 in B4m proves its integral comparison and the
actual finite etale normalization via a trace section. SP81 implements
the actual affine cover and morphisms, with validation complete.
Localization/overlap compatibility, cocycles, gluing, the global Galois action and
independent Chow--Betti generation remain subsequent steps.

### B4l. Select the actual generic evaluation factor

`ReducedArtinianFactor.lean` constructs a specified field-quotient factor
of a reduced Artinian algebra from the existing maximal-ideal product
decomposition. For any surjective `f:P -> N`, the equivalence
`P ≃ N × Π_{I ≠ ker(f)} P/I` has first projection exactly `f`.
Its inverse image `e` of `(1,0)` satisfies `e²=e`, `f(e)=1`,
`e*x=0 ↔ f(x)=0` and `ker(f)=(1-e)`. Value one and annihilation of
the kernel determine it uniquely, without a separate idempotence premise.

`NormalClosureFactor.lean` proves `P_K` finite without separability and
etale under `Algebra.IsSeparable K L`. Reduced Artinianness follows;
the existing surjectivity of `ev_K` then selects the actual marked field
factor. Write `Q_m=Π_{I ≠ m} P_K/I`, `Φ_m:P_K ≃_K N × Q_m`, and
`e_m=Φ_m⁻¹(1,0)`, where `m=ker(ev_K)`. The first-projection identity
`pr₁∘Φ_m=ev_K` is equality of algebra homomorphisms, not a supplied
compatibility condition. All carriers, the field marking and the
evaluation remain unchanged. The sixteen APIs comprise nine generic
and seven normal-closure declarations. Both leaves compile without
warnings; the 3195-job full build passes. The focused suite and four
fresh neighbor suites pass 123 examples and 60 enforced standard-three
axiom audits. The fresh unchanged dependency audit passes six primary
endpoint contracts and two support reports. The PDF and independent
mathematical/Lean--TeX reviews pass; detailed validation is in the
SP79 parity-queue entry.

This is an algebra-factor selector, not a new Chow projector. It does
not provide a unital `K`-algebra section `N -> P_K`: the other factors
need not admit a `K`-algebra map from `N`. Stacks Lemma 10.143.4,
Tag 00U3, is checked for the standard classification of etale
field-algebras only; the selected factor and map comparisons are direct
Lean proofs.

SP80 in B4m constructs an integral selector directly using the unramified
separability tensor and integral trace. This bypasses the proposed proof
that the whole `P_B` is integrally closed inside `P_K`; that stronger
statement is not asserted. The idempotent equation alone would not
establish membership in `P_B`. The field decomposition and this integral
construction are compared through the existing `β_Σ`, with no new
field marking or chosen factor.

### B4m. Construct the actual integral factor by the trace section

SP80 is proved and validated. Let `B` be a
normal domain, `K` its specified fraction field, `N/K` finite, and
`T=IntCl_B(N)`. For a formally unramified, essentially finite-type
`B`-algebra `S` and an actual `B`-algebra map `f:S -> T`, the existing
unramified separability tensor supplies an `S`-linear section
`T -> S⊗_B T`. Contract its second factor by the integral trace `T -> B`.
`UnramifiedIntegralFactor.lean` thereby constructs a `B`-linear map
`r:T -> S` with `r(f(s)*t)=s*r(t)`.

Assume the image of `S` in `N` spans `N` over `K`. Its separability
tensor then centralizes both field factors. The direct contraction
identity in `SeparabilityTrace.lean` shows `f(r(t))=t` for every `t∈T`.
Thus the entire integral evaluation is surjective. Setting `E=r(1)`
gives `E*s=r(f(s))`, `E²=E`, `f(E)=1`, `E*s=0 ↔ f(s)=0`, and
`ker(f)=(1-E)`. This argument uses neither Noetherianity of `B`,
normality or flatness of `S`, nor surjectivity as an input. The section
is a linear map with the displayed source-action law, not an asserted
unital algebra map.

For the marked normal closure, `normalizationTensorEvaluation_span` in
`NormalizationBaseChange.lean` derives the spanning condition from
SP78's full evaluator square and the proved surjectivity of `ev_K`.
An actual finite normal etale intermediate `B`-algebra `A`, with the
specified fraction field `L` and compatible scalar towers, supplies the
finite etale structure on the existing `P_B` from SP77. The specialization
in `NormalizationIntegralFactor.lean` gives `r_B:T -> P_B`,
`E_m=r_B(1)`, and an evaluation-preserving algebra equivalence
`P_B/(1-E_m) ≃_B T`. Finiteness descends through this actual quotient.
The same surjective evaluation and complementary-kernel formula identify
`T` with localization of `P_B` away from `E_m`; etaleness follows by
localization and composition. No second normalization model, separately
supplied integral image, or generic-to-integral normality premise is used.

Under `Algebra.IsSeparable K L`, comparison with the previously selected
generic idempotent gives `β_Σ(1⊗E_m)=e_m`. The base-change map and both
evaluators remain the existing ones. Separability is required for this
comparison with SP79, not an additional premise of the integral section
or whole-ring finite-etale conclusion.

The exact standard source checked for this route is
[Stacks, Lemma 10.151.4, Tag 02FL](https://stacks.math.columbia.edu/tag/02FL),
for the unramified diagonal localization and separability tensor only.
The trace contraction, actual section, integral factor and normalization
identification are direct project proofs. Full-source normality remains
unproved and unnecessary for this route. All 28 APIs compile without
warnings. The full build passes 3198 jobs with only the two unchanged
Challenge warnings. The focused suite and five fresh neighbor suites
pass 153 examples and 88 enforced standard-three axiom audits. The
unchanged dependency audit passes six primary contracts and two support
reports. The 79-page PDF (826296 bytes), eight-page visual review and
independent mathematical/Lean--TeX reviews pass. The central inventory
is 940 checks, 565 examples and 832 reports; its historical prefix is
unchanged and was not rerun in full. The SP80 parity-queue entry records
the complete validation.

The focused suite verifies the ring-level specialization to an actual
finite dominant etale morphism and a nonempty affine base chart. Both
section-ring normality inputs follow from normal stalks; the original
function fields, structural maps and marked normal closure give the
finite etale normalization without a Noetherianity premise. SP81 in B4n
implements the named actual affine normalized cover, its structural maps
and marked refinement as finite etale morphisms; the checkpoint is validated.
Localization/overlap compatibility, cocycles, gluing and the global
Galois action remain subsequent steps. The earlier affine-cover
interfaces retain their stronger base-normality/Noetherianity and
upstairs-normal-stalk inputs. Deriving the stalk inputs from smooth
geometry and the independent Chow--Betti generation problem remain separate.

### B4n. Construct the actual finite etale affine refinement

SP81 is proved and validated. For integral
schemes and a finite dominant etale morphism `p:Y -> X`, let `U` be a
nonempty affine open, `V=p⁻¹U`, `B_U=Γ(X,U)`, and `A_U=Γ(Y,V)`.
Normal stalks on `U` and `V` are explicit. They give normal section
rings; the original function fields, scalar maps and marked normal
closure are retained. `FiniteEtaleNormalClosure.lean` promotes SP80's
ring-level specialization to the named
`functionFieldNormalClosure_normalization_finite_etale` and constructs
`finiteEtaleAffinePreimageNormalizedCover` in the existing `NormalizedCover`
type. Its visible scheme and map are the actual `V` and the existing
`finiteAffinePreimageNormalizationIso`. No Noetherianity, second field
marking or new cover package is introduced. The normal-closure datum
equality is literal, and full visibility gives boundary separation.

The existing structural map from the normal-closure normalization to
`Spec B_U`, and its composite to the actual `U` through the canonical
affine presentation, are finite etale. The new refinement to `V` is the
original marked normalization leg followed by the inverse of that same
visible normalization isomorphism. Composing back with the isomorphism
recovers the original leg. Composing with the actual restricted `p`
gives exactly the chart structural map, and the corresponding composite
over `X` is also proved. Finiteness of this refinement comes from the
actual finite algebra map; etaleness follows from the exact factorization
between schemes etale over `U`.
The manuscript writes the same chartwise normalization as `Z_U`, its
structural map as `π_U:Z_U -> U`, and its refinement as `λ_U:Z_U -> V`;
the factorization is `p|_V∘λ_U=π_U`.
Both maps are surjective by lying over for the actual injective integral
normalization maps. The separate theorem for `π_U` needs only a dominant
map of integral schemes and the nonempty affine chart, with no finite,
etale or normal-stalk premise. The theorem for `λ_U` uses finite dominant
`p` and normal stalks on `V`, but neither etaleness nor normality on `U`.
The finite-etale endpoints retain the stated `hX` and `hY` hypotheses.

The scheme-etale conclusion uses the actual intermediate morphism's
local standard-smooth presentations. The generic helper
`piTensorProduct_ringHomProperty` preserves a ring-map property stable
under isomorphism, identity, composition and base change on the existing
finite-index tensor carrier. `piTensorProduct_isEtale` in
`EtaleTensorSource.lean` applies this to the presentations defining
scheme etaleness. SP80's surjective evaluation and complementary-idempotent
kernel identify `Spec(ev_B)` as an open immersion, so its composite with
that etale tensor source is etale. A general `Algebra.Etale`-to-`Etale`
converse is absent from the pinned API and is not postulated here.

All 19 APIs compile without warnings in the 2761-job scoped build:
seventeen in the main module and two tensor helpers. The 81-page PDF
(831678 bytes) has a clean final warning/reference/box scan and passes
visual review of pages 12, 13, 61, 72 and 78. Independent geometry and
Lean--TeX reviews pass. The focused suite passes 25 examples and all
19 enforced standard-three axiom audits without warnings. Five fresh
neighbor suites also pass; the six suites total 146 examples and
89 enforced audits, with no warnings or errors. The full build passes
3200 jobs with only the two unchanged Challenge warnings. The unchanged
dependency audit passes six primary contracts and two support reports.
All nineteen API parity checks pass. The static central inventory is
959 checks, 565 examples and 851 reports; its historical prefix is
unchanged and the historical file was not re-elaborated. The SP81
parity-queue entry records the complete validation. Standard
composition/base-change/open-immersion stability and the etale cancellation
law have been checked in their exact source scope; the marked cover and
factorization identities are direct project constructions.

The next bounded localization step is B4o below; overlap comparisons,
cocycle identities, gluing and compatibility of the global Galois action
follow it. The chartwise construction is not itself a gluing theorem.
Deriving the normal-stalk inputs from smooth geometry and Chow--Betti
generation remain separate.

### B4o. Localize the same normalization and restrict the actual chart

SP82 is proved and validated. Its 28 production APIs compile cleanly in
the 2764-job scoped build; the focused suite passes 39 examples and
28 enforced standard-three axiom audits without warnings or errors.
For compatible base algebras `B -> C -> E`, retain the existing
`IntCl_B(E)` and `IntCl_C(E)` as subrings of the same `E`. The canonical
map `rho^E_{B,C}` keeps each ambient element unchanged. Identity,
composition and naturality with an ambient `C`-algebra homomorphism are
proved strict map equalities. If `C` is the localization of `B` at `M`,
the comparison exhibits `IntCl_C(E)` as the localization of `IntCl_B(E)` at
the images of `M`. The `C`-action on `E` and scalar-tower law already
encode that the denominators become units in the unchanged ambient ring.
No normality, Noetherianity or finite-field-extension hypothesis is
needed for this algebraic comparison.

For principal localization, the resulting geometric identification is

\[
 \operatorname{Spec}\operatorname{IntCl}_{B_f}(E)
 \simeq \mu_E^{-1}(D(f))
 \subseteq \operatorname{Spec}\operatorname{IntCl}_{B}(E).
\]

The tensor comparison `C tensor_B IntCl_B(E) ~= IntCl_C(E)` preserves
the actual scalar map and ambient inclusion on pure tensors. Its
contravariant map `j^E=Spec(rho)` satisfies structural and naturality
squares, together with the generic identity and composition laws.
The actual adapter uses an integral scheme's existing section rings,
restriction maps and ambient-field scalar towers. It retains the same
normal closure rather than choosing another over the smaller chart.

For any nonempty affine `W <= U`, write `j^N_{W,U}:Z_W -> Z_U` for
this restriction and `iota:W -> U`, `tilde-iota:p⁻¹W -> p⁻¹U` for the
actual inclusions. The two proved equalities are
`pi_U after j = iota after pi_W` and
`lambda_U after j = tilde-iota after lambda_W`. The latter uses the
proved restriction naturality of the existing normalization isomorphism.
The structural square requires dominant `p`; the marked square adds
finiteness and normal stalks on the two inverse images. Neither square
requires etaleness, base normality or Noetherianity. Principal subcharts
also have the proved actual localization/open-immersion endpoints.

The inventory is 17 generic localization APIs, nine actual-restriction
APIs and two marked normal-closure restriction APIs. Three fresh neighbor
suites also pass; the four suites total 107 examples and 71 audits,
without warnings or errors. The full build passes 3203 jobs with only
the two unchanged Challenge warnings. The unchanged dependency audit
passes six primary contracts and two support reports. All 28 API parity
checks and independent review pass. The 81-page PDF (835379 bytes)
has a clean final log and visual review of pages 13, 14, 61, 62, 73,
74 and 81. The static central inventory is 987 checks, 565 examples
and 879 reports; its historical prefix is unchanged and was not
re-elaborated in full. The SP82 parity-queue entry records the complete
validation.

SP83 supplies the actual restriction coherence and affine inverse-image
comparisons in B4p below; SP84 constructs the locally directed diagram
and global gluing in B4q. SP85 identifies the actual global inverse-image
charts in B4r; SP86 proves target-local affine/finite/etale transport in
B4s and constructs the actual finite-etale global normal-closure map.
SP87 descends the original marked refinement in B4t, and SP88 proves
its finite etaleness in B4u. SP89 proves both original global maps
surjective in B4v; SP90 descends the compatible actions in B4w.
SP91 proves normal local rings of the same scheme in B4x; SP92 proves
global integrality in B4y. SP93's marked function-field comparison and
action faithfulness are proved and validated in B4z;
normal stalks from smooth geometry and
Chow--Betti generation are separate obligations.

### B4p. Coherent affine inverse-image opens

Retain the same `Z_U = Spec IntCl_{Gamma(U)}(N)` and original
`mu_U : Z_U -> X`. The actual `j^N_{W,U}` satisfy identity, composition
and common-refinement diamonds, and commute with `mu_U`. For arbitrary
nested nonempty affine opens `W <= U`, the map is an open immersion
whose range is exactly `mu_U^-1(W)`. Thus the local comparison is an
actual open-subscheme identification, not just a field isomorphism.

Common principal neighborhoods in the two charts provide injectivity,
local open immersion and both range inclusions. No separatedness or
affineness of intersections is assumed. No finiteness, normality or
Noetherianity is needed beyond integral `X`, nonempty affine charts and
the fixed field extension. Seven coherence/range adapters and three
arbitrary-affine endpoints compile cleanly in the 2740-job scoped build.
SP83 is validated: the focused suite passes 21 examples and ten exact
standard-three axiom audits. With the unchanged SP82 and SP81 suites,
the total is 85 examples and 57 audits, all clean. The full build passes
3205 jobs with only the two existing Challenge placeholder warnings;
the unchanged dependency audit passes six primary contracts and two
support reports. The 83-page PDF (839977 bytes), final log, seven-page
visual review and all ten API parity checks pass. The static central
inventory is 997 checks, 565 examples and 889 reports; its historical
prefix is unchanged and was not re-elaborated in full.

The locally directed diagram and gluing consumer are now implemented
in B4q. The chain identities alone did not supply that package; the
pointwise common-refinement proof is an additional step. In particular,
`Spec IntCl Gamma(U intersect W)` is not identified with the geometric
overlap when the intersection is non-affine.

### B4q. Inclusion-indexed normalization diagram and global gluing

Let `A^times(X)` be the inclusion-ordered subtype of actual nonempty
affine opens. `affineNormalizationDiagram` forms the functor `F_N`
with objects the existing `Z_U` and arrows the actual `j^N_{W,U}`.
`affineNormalizationBaseCocone` is the original cocone `c_N` to `X`.
The diagram's arrows are open immersions and have exactly SP83's
inverse-image ranges.

The required `(F_N comp Scheme.forget).IsLocallyDirected` is proved
directly: equal images of two chart points in a common upper chart
have the same original base point, so a common principal neighborhood
gives a smaller nonempty affine chart. The exact range lifts one point;
injectivity in the upper chart gives the other equality. This uses a
common upper chart only when it occurs in the locally directed premise,
not an assumed upper affine chart for every pair.

Mathlib's `AlgebraicGeometry/Gluing.lean` now supplies `HasColimit` and
`Scheme.IsLocallyDirected.openCover` for this proved instance.
`GluedNormalization.lean` constructs `Z_N = colimit F_N` with the
original chart open immersions `jmath_U`, their open cover, and
`mu_N : Z_N -> X` induced by `c_N`. It proves
`mu_N jmath_U = mu_U`, transition naturality, the common-refinement
criterion for equality of chart points in `Z_N`, and extensionality
of maps out of `Z_N` from their chart restrictions.

The 16 public APIs require integral `X` and a fixed field extension of
its original function field; they add no finite-degree, normality,
Noetherianity or separatedness hypothesis. The original normalization
carriers and scalar maps are retained. The manuscript counterpart is
`prop:normalization-gluing`; Stacks 01JB/01JC give background for scheme
gluing, not a substitute for the proved locally directed condition.

SP84 is validated: both production modules compile cleanly in
2741/2742-job scoped builds. The focused suite passes 40 examples and
16 exact standard-three axiom audits. With the unchanged SP83, SP82
and SP81 suites, the total is 125 examples and 73 audits, all clean.
The full build passes 3207 jobs with only the two unchanged Challenge
placeholder warnings. The unchanged dependency audit passes six primary
contracts and two support reports without warnings. The 84-page PDF
(845594 bytes) has a clean final log and passes visual review of pages
14, 15, 63, 64, 75, 76 and 82. All 16 API parity checks and independent
Lean--TeX review pass. The static central inventory is 1013 checks,
565 examples and 905 reports; its historical prefix is unchanged and
was not re-elaborated in full.

The exact global chart comparison planned at SP84 is implemented in
B4r below. Global affine/finite/etale properties under the appropriate
hypotheses, marked refinement `lambda`, compatible Galois-action
descent, normal stalks from smooth geometry and Chow--Betti generation
remain separate; the glued model's name does not assert those properties.

### B4r. Original normalization charts as global inverse-image schemes

`GluedNormalizationChart.lean` proves the global equality
`range(jmath_U) = mu_N^-1(U)` and its equality-of-opens version. For
`z` with `mu_N(z) in U`, the constructed open cover gives `b in Z_V`
with `jmath_V(b)=z`. A common principal neighborhood
`W <= U intersect V` of `mu_V(b)` gives a lift `w in Z_W` by the exact
transition range. Transition naturality then gives
`z = jmath_U(j^N_{W,U}(w))`. The forward inclusion follows from the
exact original structural formula.

Mathlib's `Scheme.Hom.isoOpensRange` and the proved equality of opens
construct `e_U : Z_U ~= mu_N^-1(U)` as an actual scheme isomorphism.
Writing `kappa_U : mu_N^-1(U) -> Z_N` for the open inclusion, the two
proved inclusion formulas are `kappa_U e_U = jmath_U` and
`jmath_U e_U^-1 = kappa_U`. The restricted global map composed with
`e_U` is exactly the original normalization structural map
`pi_U : Z_U -> U`, not merely a pointwise comparison over `X`.
For `W <= U`, the square formed by `j^N_{W,U}`, `e_W`, `e_U` and
the actual inverse-image inclusion `kappa_{W,U}` commutes as scheme
morphisms.

These seven public APIs retain integral `X`, the same fixed extension
of its original function field, and the original germ-derived scalars.
No finite-degree, normality, Noetherianity or separatedness hypothesis
is added. The manuscript counterpart is
`prop:normalization-global-chart`. Stacks 01LH supplies the relative
basis-gluing context; the global chart equality and comparison maps
are proved directly for the already constructed colimit, without a
new source axiom or replacement normalization model.

SP85 is validated: all seven production APIs compile cleanly in the
2743-job scoped build. The focused suite passes 29 examples and seven
exact standard-three axiom audits without warnings. The full build
passes 3208 jobs with only the two unchanged Challenge placeholder
warnings. The unchanged dependency audit passes six primary contracts
and two support reports without warnings. No fresh neighbor-suite pass
is claimed. The 84-page PDF (848404 bytes) has a clean final log and
passes visual review of pages 15, 16, 64, 65, 75, 76 and 84. All seven
exact API parity checks and independent Lean--TeX review pass. The
static central inventory is 1020 checks, 565 examples and 912 axiom
reports; its historical prefix is unchanged and was not re-elaborated
in full.

The target-local consumer, supplied in B4s below, uses `e_U` and its structural
formula to establish `IsAffineHom` for `mu_N`, then transport the
appropriate chartwise finite/etale inputs to the global map.
`IsAffineHom.isAffine_preimage` asks for every affine open; B4s uses
the nonempty affine-basis cover, which covers any scheme, to avoid
requiring a normalization over the empty open. The finite/etale transfer
uses target-locality and the restricted-map isomorphism, retaining
SP81's explicit normal-stalk inputs rather than
silently deriving them from smoothness. Descent of the marked refinement
and compatible Galois action follows separately.
Global normality, normal stalks from smooth geometry and Chow--Betti
generation are not consequences asserted by SP85.

### B4s. Target-local properties and the actual global finite-etale normal closure

The nonempty affine opens indexed by `NonemptyAffineChart X` have
supremum `top` for every scheme `X`: each point has an affine
neighborhood, and an empty scheme requires no chosen chart. This
allows the proof to use the existing target-locality interface
`IsZariskiLocalAtTarget.iff_of_iSup_eq_top` without constructing a
normalization over an empty affine chart.

For integral `X` and a fixed extension `N` of its original function
field, let `pi_U : Z_U -> U` be the original map
`normalizedModelToBase Γ(X,U) N` followed by `hU.isoSpec.inv`.
For any target-local morphism property `P`, SP85's actual comparison
`e_U` and exact equality `(mu_N restricted to U)e_U = pi_U` give
`P(mu_N) iff forall U, P(pi_U)`. This is an equivalence of properties
of the actual scheme maps, not a pointwise or section-ring surrogate.

Both the source and target of `pi_U` are affine. Hence the original
global `mu_N` is an affine morphism without a finite-degree or
normal-base hypothesis. Finiteness and scheme etaleness each satisfy
the same exact chartwise equivalence. These are the five public APIs
in `GluedNormalizationProperties.lean`; the manuscript counterpart is
`prop:normalization-target-local`.

The sixth API, `functionFieldNormalClosure_glued_finite_etale` in
`FiniteEtaleGluedNormalClosure.lean`, supplies an actual geometric
specialization. Let `p : Y -> X` be dominant, finite and etale, with
integral `X` and `Y`, and assume explicitly
`forall x, IsIntegrallyClosed (X.presheaf.stalk x)` and
`forall y, IsIntegrallyClosed (Y.presheaf.stalk y)`.
Retain the function-field map induced by `p` and its original marked
`N_p = normalClosure K(X) K(Y) (AlgebraicClosure K(Y))`.
SP81 proves finite etaleness of each `pi_U`; the equivalences above
prove `IsFinite mu_(N_p)` and `Etale mu_(N_p)`. This is the actual
map of the existing glued model, not another existential cover.
The manuscript counterpart is `cor:normal-closure-global-finite-etale`.

There is no Noetherian, perfect-field or separatedness premise and no
new source axiom or geometric input package. Stacks 01S8, 01WI and
02GJ supply the corresponding target-locality background; the Lean
proof uses Mathlib's locality and isomorphism-transport instances.
Normal stalks are explicit inputs, not consequences silently inferred
from the intended smooth projective application.

SP86 is validated: all six production APIs compile cleanly in the
2770-job scoped build. The focused suite passes 31 examples and six
exact standard-three axiom audits without warnings. The full build
passes 3210 jobs with only the two unchanged Challenge placeholder
warnings. The unchanged dependency audit passes six primary contracts
and two support reports without warnings. No fresh older neighbor-suite
pass is claimed. The 86-page PDF (852527 bytes) has a clean final log
and passes visual review of pages 15, 16, 65, 77, 82, 83 and 84. All
six exact API parity checks and independent Lean--TeX review pass.
The static central inventory is 1026 checks, 565 examples and 918 axiom
reports; its historical prefix is unchanged and was not re-elaborated
in full.

SP87 below descends the marked refinement to `Y`. Its applicable global
properties and Galois-action descent remain separate. Global normality
and surjectivity need their own checks;
normal stalks from smooth geometry and Chow--Betti generation remain
separate. Finite etaleness alone is not the Hodge class-generation
argument.

### B4t. Descent of the original marked refinement

Retain the original function-field map of a finite dominant morphism
`p : Y -> X` between integral schemes and the marked normal closure
`N_p` in `AlgebraicClosure K(Y)`. Assume explicitly that every stalk
of `Y` is integrally closed. The original affine refinement
`lambda_U : Z_U -> p^-1(U)` is defined with this marking and the
original germ-derived scalar maps. Compose it with the actual open
inclusion `iota_(V_U) : V_U -> Y`, where `V_U = p^-1(U)`.

The proved chart-restriction square makes these maps into
`affineNormalClosureRefinementCocone` on the existing diagram. Its
colimit descent is `gluedNormalClosureToCover`, the actual global
`lambda : Z_(N_p) -> Y`. The exact cocone formula is
`lambda jmath_U = iota_(V_U) lambda_U`, using ordinary mathematical
composition order. The original affine factorization then gives
`p lambda = mu_(N_p)` by chart extensionality. Finally, any other
scheme map to `Y` with these same marked chart formulas equals
`lambda`. This uniqueness statement uses the fixed marked local maps,
not only the triangle over `X`.

These are five public APIs in `GluedNormalClosureRefinement.lean`;
the manuscript counterpart is `prop:normal-closure-marked-refinement`.
Only finite dominance, integral `X` and `Y`, and the explicit
normal-stalk input on `Y` are required. There is no etaleness
hypothesis, normal-stalk premise on `X`, Noetherianity or perfectness.
The original field marking, normalization carriers and scalar maps
are unchanged; no source axiom or new geometric input package is
introduced. The existing colimit mapping property and proved actual
chart restriction supply the construction, without an additional
literature premise.

SP87 is validated: all five production APIs compile cleanly in the
2769-job scoped build. The focused suite passes 24 examples and five
exact standard-three axiom audits without warnings on its first run.
The full build passes 3211 jobs with only the two unchanged Challenge
placeholder warnings. The unchanged dependency audit passes six primary
contracts and two support reports without warnings. No fresh older
neighbor-suite pass is claimed. The 86-page PDF (854782 bytes) has a
clean final log and passes visual review of pages 13, 14, 16, 17, 65
and 77. All five exact API parity checks and independent Lean--TeX
review pass. The static central inventory is 1031 checks, 565 examples
and 923 axiom reports; its historical prefix is unchanged and was not
re-elaborated in full.

SP88 below proves finite etaleness of `lambda` with the corresponding
additional inputs. Surjectivity and Galois-action descent remain next.
The full group `G = Gal(N_p/K(X))` belongs to the
action over `X`; only `H = Gal(N_p/K(Y))`, for the fixed marking,
preserves `lambda`. SP87 does not yet construct this global action or
assert finite etaleness or surjectivity of `lambda`. Global normality,
normal stalks from smooth geometry and Chow--Betti generation remain
separate.

### B4u. Finite etaleness of the actual global marked refinement

`FiniteEtaleGluedRefinement.lean` has two public APIs. The generic
`isFinite_of_comp_of_isSeparated` states that for composable scheme
maps `f : A -> B` and `g : B -> C`, finiteness of `g f` and
separatedness of `g` imply finiteness of `f`. In particular, it does
not require `g` finite, nor integral schemes, normality, Noetherianity
or a ground field. This is the standard finite-cancellation input,
stated and cited in the manuscript rather than reproved there.

The actual specialization,
`gluedNormalClosureToCover_finite_etale p hX hY`, assumes integral
`X` and `Y`, dominant finite etale `p : Y -> X`, and explicitly
integrally closed stalks on both schemes. It retains the actual
SP87 map `lambda = gluedNormalClosureToCover p hY`. Its definition
still needs only SP87's weaker hypotheses; `hX` and etaleness are
inputs to this property theorem, not to the construction of the map.

SP87's exact triangle identifies `p lambda` with SP86's finite-etale
`mu_(N_p)`. Since finite `p` is separated, finite cancellation proves
`lambda` finite. Standard etale cancellation, using etaleness of
both `p` and `p lambda`, proves it etale. Thus the properties are
proved directly for the existing global map: there is no re-gluing,
chart replacement, new normalization carrier, field marking, scalar
map or source axiom. The manuscript counterpart is
`cor:normal-closure-refinement-finite-etale`.

SP88 is validated: both production APIs compile cleanly on the first
2773-job scoped build. The focused suite passes 20 examples and two
exact standard-three axiom audits without warnings on its first run.
The full build passes 3212 jobs with only the two unchanged Challenge
placeholder warnings. The unchanged dependency audit passes six primary
contracts and two support reports without warnings. No fresh neighbor-suite
pass is claimed. The 86-page PDF (856518 bytes) has a clean final log
and passes visual review of pages 16, 17, 65, 77 and 84. Both exact
API parity checks and independent Lean--TeX review pass. The static
central inventory is 1033 checks, 565 examples and 925 axiom reports;
its historical prefix is unchanged and was not re-elaborated in full.

Next prove surjectivity and descend the compatible Galois action.
The full `G = Gal(N_p/K(X))` acts over `X`; only the subgroup fixing
the marked `K(Y)` preserves `lambda`. No global action, surjectivity,
global normality, or new Hodge case follows as an asserted SP88
conclusion. Normal stalks from smooth geometry and Chow--Betti
generation remain separate.

### B4v. Surjectivity of the original global normalization and marked refinement

The two public APIs in `GluedNormalizationSurjectivity.lean` have
different minimal scopes. First, `gluedNormalizationToBase_surjective`
proves `mu_N : Z_N -> X` surjective for integral `X` and any field
extension `N` of its original `K(X)`. Neither algebraicity nor finite
degree of `N` is required. For an original nonempty affine chart with
ring `B`, the map `B -> IntCl_B(N)` is injective and integral. Lying
over gives surjectivity on spectra; the actual chart-to-base
isomorphism retains it, and SP86's target-local property comparison
gives surjectivity of the original global `mu_N`. This uses no
normality, Noetherianity or separatedness assumption on `X`.

Second, `gluedNormalClosureToCover_surjective p hY` proves the actual
marked `lambda : Z_(N_p) -> Y` surjective for finite dominant
`p : Y -> X`, integral `X` and `Y`, and explicitly integrally closed
stalks of `Y`. No etaleness or normal-stalk input on `X` is needed.
Given `y : Y`, choose an actual affine neighborhood `U` of `p(y)`.
SP81's original chart refinement `lambda_U : Z_U -> p^-1(U)` is
surjective, so it lifts `y` to a chart point. SP87's exact formula
`lambda jmath_U = iota_(V_U) lambda_U` maps that point to `y` globally.
The proof does not cancel surjectivity from `p lambda = mu_(N_p)`,
which alone would not imply surjectivity of `lambda`.

The manuscript counterpart is `prop:normalization-global-surjective`,
with these two scopes explicitly separated. Under SP86/SP88's
dominant finite-etale and normal-stalk hypotheses on both schemes,
both original global maps are therefore finite etale and surjective.
This consequence combines the existing property theorems with the
two new surjectivity theorems; it is not a third new public API or a
replacement cover. No field, normalization carrier, germ-derived
scalar map, marking, source axiom or geometric input package is added.

SP89 is validated: both production APIs compile in the 2772-job scoped
build. The focused suite passes 24 examples and two exact standard-three
axiom audits without warnings on its first run. The full build passes
3213 jobs with only the two unchanged Challenge placeholder warnings.
The unchanged dependency audit passes six primary contracts and two
support reports without warnings. No fresh neighbor-suite pass is
claimed. The 87-page PDF (859905 bytes) has a clean final log and passes
visual review of pages 17, 18, 66, 78 and 86. Both exact API parity
checks and independent Lean--TeX review pass. The static central
inventory is 1035 checks, 565 examples and 927 axiom reports; its
historical prefix is unchanged and was not re-elaborated in full.

Next descend the compatible Galois action. Its full group is over
`X`; only the subgroup fixing the marked `K(Y)` preserves `lambda`.
Global normality can be addressed as a separate bounded follow-up.
Normal stalks from smooth geometry and Chow--Betti generation remain
separate, and no new Hodge case is asserted by this surjectivity result.

### B4w. Compatible global normalization and marked-subgroup actions

For integral `X` and an arbitrary field extension `N/K(X)`, retain the
existing affine normalization automorphism `Spec(sigma^-1)`. The
inverse convention is essential for the group multiplication law.
`GluedNormalizationAction.lean` proves that these original chart
automorphisms commute with every actual restriction map. Their
natural diagram automorphism descends to an automorphism of the same
scheme colimit. Its exact chart restriction is the original affine
map, and it commutes with `mu_N`.

The identity and multiplication laws are proved as actual morphism
equalities, then packaged into
`Aut_(K(X))(N) -> Deck(mu_N)`, with a theorem retaining the exact
underlying global morphism. These ten APIs do not require `N/K(X)`
algebraic or separable, or assume finite degree, normality of `X`,
Noetherianity or separatedness. The manuscript counterpart is
`prop:normalization-global-action`.

For the marked normal closure `N_p` associated to finite dominant
`p : Y -> X` of integral schemes, assume explicitly integrally closed
stalks of `Y` only. `GluedNormalClosureAction.lean` proves that an
automorphism fixing the marked `K(Y)` preserves the actual
`lambda : Z_(N_p) -> Y`. First its inverse fixes the same embedded
field. Extensionality for the original affine ring map proves the
local marked square; cancellation of the actual affine chart
isomorphism gives compatibility with `lambda_U`. The global chart
formula and morphism extensionality then give compatibility with
`lambda`. The proof does not cancel `p` from the structural triangle.

The fixing subgroup thus maps into `Deck(lambda)` with precisely the
same underlying global automorphisms as the action over `X`. These
five marked APIs and the manuscript
`prop:normalization-marked-action` require no etaleness, normal-stalk
input on `X`, separability, Noetherianity or perfectness. All chart
carriers, field markings and germ-derived scalar maps remain fixed.
The construction reuses the existing affine action and colimit APIs;
it introduces no source axiom or geometric hypothesis package.

SP90 is validated: the generic and combined action scoped builds pass
2743 and 2771 jobs. The focused suite passes 30 examples and 15 exact
standard-three axiom audits without warnings. The full build passes
3215 jobs with only the two unchanged Challenge placeholder warnings.
The unchanged dependency audit passes six primary contracts and two
support reports without warnings; no fresh neighbor-suite pass is claimed.
The 89-page PDF (864292 bytes) has a clean final log and passes visual
review of pages 17, 18, 19, 67, 68 and 80. All 15 exact API parity
checks and independent Lean--TeX review pass. The static central inventory
is 1050 checks, 565 examples and 942 axiom reports; its historical prefix
is unchanged and was not re-elaborated in full.

SP91 below addresses global normality. Faithfulness,
fiber comparison and a torsor or Galois-cover identification remain
separate. Fixing the marked `K(Y)` is a sufficient condition for
preserving `lambda`, not a proved converse or full-stabilizer
identification. Normal stalks from smooth geometry and Chow--Betti
generation remain separate; the action construction does not assert
a new Hodge case.

### B4x. Normal local rings of the original glued normalization

For integral `X` and any extension `N/K(X)`,
`GluedNormalizationNormality.lean` proves that every actual local ring
of the original `Z_N` is a domain and integrally closed. The underlying
affine result is stronger: any commutative ring `B` mapping to a field
`N` has an integrally closed integral-closure ring `IntCl_B(N)`.
Integral closure is closed under elements of `N` integral over it;
the injective map `Frac(IntCl_B(N)) -> N` pulls this property back to
its own fraction field. No equality of those fields is asserted.

The original affine stalk isomorphisms identify local rings with
prime localizations of these domain coordinate rings. Localization
preserves integral closedness. Every global point lifts to an original
chart, and its open-immersion stalk map is an isomorphism. This transfers
both properties to the same global scheme, giving four public APIs and
the manuscript counterpart `prop:normalization-global-normal`.

This requires no algebraicity, finite degree, separability, normality
of `X`, Noetherianity, or separatedness. For the actual marked field
`N_p`, it also needs no normal-stalk premise on `Y`. The original germs,
field marking, charts, and colimit are unchanged. Normality is stated
as domain and integral closedness of every stalk; neither a scheme
`IsNormal` class nor global `IsIntegral` is introduced.

SP91 is validated: all four production APIs compile in the 2743-job
scoped build. The focused suite passes 24 examples and four exact
standard-three axiom audits without warnings. The full build passes
3216 jobs with only the two unchanged Challenge placeholder warnings.
The unchanged dependency audit passes six primary contracts and two
support reports without warnings; no fresh neighbor-suite pass is claimed.
The 89-page PDF (866193 bytes) has a clean final log and passes visual
review of pages 15, 16, 67, 68 and 80. All four exact API parity checks
and independent Lean--TeX review pass. The static central inventory is
1054 checks, 565 examples and 946 axiom reports; its historical prefix
is unchanged and was not re-elaborated in full.

SP92 below addresses global integrality; the marked function-field
comparison remains next. Faithfulness, fiber comparison and a torsor or Galois-cover
identification remain separate, as do normal stalks from smooth geometry
and Chow--Betti generation. This normality theorem asserts no new Hodge
case and does not weaken the hypotheses of the existing refinement.

### B4y. Integrality of the original glued normalization

For integral `X` and arbitrary `N/K(X)`, four APIs in
`GluedNormalizationIntegrality.lean` establish pairwise chart overlap,
reducedness, irreducibility and integrality of the same glued `Z_N`.
The original base opens intersect by irreducibility of `X`. An actual
common affine refinement has a nonempty integral normalization; its
original restriction maps witness an intersection of the global chart
images. These irreducible open images cover the scheme, and their
overlaps force global irreducibility. Nonemptiness is proved internally.

SP91's domain stalks make the global scheme reduced. The reduced and
irreducible criterion supplies its `IsIntegral` instance, giving section
domains on nonempty opens and access to the intrinsic function field.
The manuscript counterpart is `prop:normalization-global-integral`.
No algebraicity, finite degree, separability, base normality,
Noetherianity or separatedness is used. The actual `N_p` specialization
needs no normal-stalk premise on `X` or `Y`; all original chart maps,
germs, fields, markings and the colimit are retained. Integrality does
not identify the intrinsic function field with arbitrary ambient `N`.

SP92 is validated: all four production APIs compile in the 2744-job
scoped build. The focused suite passes 24 examples and four exact
standard-three axiom audits without warnings. The full build passes
3217 jobs with only the two unchanged Challenge placeholder warnings.
The unchanged dependency audit passes six primary contracts and two
support reports without warnings. A fresh rerun of the unchanged SP91
focused suite passes its 24 examples and four exact standard-three
axiom audits without warnings; no other fresh neighbor-suite pass is
claimed. The 89-page PDF (867807 bytes) has a clean final log and passes
visual review of pages 15, 16, 67, 68, 80 and 87. All four exact API
parity checks and independent Lean--TeX review pass. The static central
inventory is 1058 checks, 565 examples and 950 axiom reports; its
historical prefix is unchanged and was not re-elaborated in full.

Next address marked function-field comparison. Faithfulness,
fiber/torsor comparison, normal stalks from smooth geometry and
Chow--Betti generation remain separate. No new Hodge case is asserted.

### B4z. Marked function-field comparison and action faithfulness

The checkpoint has 19 public APIs across four production modules.
For integral `X` and finite `N/K(X)`, localize each original
`T_U = IntCl_{Γ(X,U)}(N)` to identify its fraction field with `N`.
Compose that canonical fraction-field equivalence with the actual
generic-stalk isomorphism of the original chart open immersion.
Restriction compatibility and common affine refinements make the
resulting `e : K(Z_N) ≃ N` independent of the chart. The actual
structural map is retained: `e(mu^* a) = a` through the supplied
`K(X)`-algebra structure on `N`.

The original action was built from inverse ring automorphisms.
Accordingly its comparison is `e(a_sigma^* b) = sigma^{-1}(e(b))`,
not the direct `sigma` formula. Since `e` is onto, this also proves
faithfulness of the existing action. The finite-extension hypothesis
is part of this checkpoint; earlier arbitrary-extension normality and
integrality do not assert that the ambient field equals `K(Z_N)`.

For finite dominant `p : Y -> X` with integral `X/Y` and normal
stalks of `Y`, use the original `N_p` and `functionFieldNormalClosureData p`.
The canonical affine-preimage normalization isomorphism and original
marked chart maps give `e(lambda^* c) = D.embedding c`. No normality
of `X`, etaleness, separability or Noetherianity is needed. No new field,
marking, glued carrier or geometric input package is substituted.
The manuscript counterparts are
`prop:normalization-function-field-comparison` and
`cor:normalization-marked-function-field`.

SP93 is validated: all 19 production APIs compile in the 2779-job
scoped build. The focused suite passes 35 examples, 19 declaration checks
and 19 axiom audits; every observed axiom set is exactly the standard
three, with no warnings. The full build passes 3221 jobs with only the
two unchanged Challenge placeholder warnings at lines 33 and 46 and
no new production warnings. The unchanged dependency audit passes six
primary contracts and two support reports without warnings. Fresh
SP92 and SP90 focused reruns pass 24 examples/four audits and 30
examples/15 audits respectively, all with exactly the standard three
axioms and no warnings; no other fresh neighbor-suite pass is claimed.
The 90-page PDF (874726 bytes) has a clean final log and passes visual
review of pages 18, 19, 69, 81 and 82. All 19 API parity checks and
independent Lean--TeX scope review pass. The static central inventory
is 1077 checks, 565 examples and 969 axiom reports; its historical
prefix is unchanged and was not re-elaborated in full.

Next reconstruct arbitrary deck transformations and compare the full
deck group. Fiber/torsor comparison, a characterization of the full
stabilizer of `lambda`, normal stalks from smooth geometry and Chow--Betti
generation remain separate. No new Hodge case is asserted.

### G0. Smooth projective setting and candidate constructions

Keep the following three outcomes distinct: a formalization of a known
geometric case; a projector-extension/realization theorem; and a new
class-generation theorem. Success at the first two is not automatically
the third. Keep one manuscript; these are proof scopes, not separate papers.

Comparison and main-setting decision assessed on 2026-09-17. Work with a
smooth projective complex target `X` and a specified codimension `p`.
For the finite etale branch, take `X` connected and distinguish an auxiliary
cover `Y -> X` from the target. Galois closure supplies deck-group structure;
neither it nor abelian geometry is a prerequisite for trace descent.
Cycle-map targets below use untwisted rational Betti degree `2p`; the
corresponding class line has Tate type `Q(-p)` when packaged as a Hodge morphism.

| Candidate | Cycles and intended Betti image | Priority and first missing geometric bridge |
| --- | --- | --- |
| Smooth projective `X`, with an optional connected finite etale cover `f:Y -> X` | Explicit cycles on `X`, or cycles on `Y` representing `f^*` of the prescribed Hodge classes | Main setting. Identify geometric hypotheses and calculate the cycle-class image; smoothness, projectivity and existence of a cover alone do not prove generation. |
| Upstairs projective bundle `Y=P_S(V)` over a smooth projective base of dimension at most two | Powers of the relative hyperplane class applied to pullbacks of fundamental classes, divisors and points on `S` | Optional deferred non-abelian example. Its classical generation and closure-stability deductions are preserved below; PB0's polynomial chart is its first Lean target if resumed, not the current work order. This does not restrict the main target to such covers. |
| Projective line, `p=1` | Point divisors and their degree; a minimal positive-dimensional normalization test | Calibration only. Actual `Proj` exists; its polynomial specialization, charts, divisor calculation and genuine `H_B^2` comparison still need construction. It does not supply the elliptic-cover family. |
| A. Pointed elliptic curve `E/C`, `p=1` | Point divisors; the first comparison is `cl(D) = deg(D) cl([0])`, with `cl([0])` generating the independently computed `H_B^2(E,Q)` | Optional seed for the abelian-covered example. Build the actual proper curve and chart/point identifications, then principal-degree zero and the positive-degree Betti comparison. Do not identify `CH^1(E)_Q` itself with `Q`. |
| Powers `E^n` and abelian varieties isogenous to them, `0 <= p <= n` | Products of divisor classes, including endomorphism-graph contributions when needed; these generate the rational Hodge classes | Optional known-generation example. `E^2,p=1` tests factors and graph divisors; higher powers need actual intersection/cup compatibility and the divisor-generation theorem. |
| Smooth projective targets finite-etale-covered by that upstairs class | Degree-normalized pushforwards of products of upstairs divisors | Optional worked subclass, detailed below. Genuine finite-cover Chow pushforward and Betti trace are missing; Galois closure adds a stable deck-group presentation. |
| B. Kuga--Sato compactification and Scholl's signed projector | The cuspidal factor lies in degree `k+1` and has only types `(k+1,0)` and `(0,k+1)` for fiber power `k >= 1` | Later projector/boundary test. This factor has no nonzero rational `(p,p)` classes, so it is not the first nonzero class-generation target. This says nothing comparable about every other factor of the whole variety. |

The optional elliptic seed uses the divisor/Chern-class comparison in
[Deligne, section 2(iii)](https://www.claymath.org/wp-content/uploads/2022/06/hodge.pdf).
The known upstairs coverage result is stated in
[Milne, *Shimura varieties and moduli*, proof of Theorem 9.17, Step 1,
printed p. 519](https://www.jmilne.org/math/xnotes/svhIP.pdf): Hodge classes
on powers of an elliptic curve are generated by divisor classes. Passing
to an isogenous abelian variety uses the rational cohomology isomorphism
and compatibility with divisor pullback. This is not a result for arbitrary
abelian varieties or all products of arbitrary curves.

For B, [Scholl, Theorem 1.2.1 and section 1.2.2](https://www.dpmms.cam.ac.uk/~ajs1005/preprints/mf.pdf)
identifies the selected Chow factor with parabolic cohomology.
[Zucker, section 12, Proposition 12.5 and Lemmas 12.14--12.15](https://www.math.stonybrook.edu/~cschnell/mat690/Zucker.pdf)
gives its Hodge types. The absence of a diagonal component is the deduction
used in the table; a Tate twist shifts both indices equally and does not
change this conclusion. Products or other factors require a new target
comparison. Scholl's individual-newform decomposition in Theorem 1.2.4
uses homological motives, not a proved decomposition modulo rational equivalence.

Higher-dimensional Abelian-type Kuga families (candidate C) remain
deferred. [Wildeshaus, Theorems 0.1(d) and 0.2](https://arxiv.org/pdf/1211.5327)
extends an existing Chow idempotent and compares intermediate-extension
realizations in its specified setting; it does not supply arbitrary
Hodge-class generation.

#### General smooth projective cover construction

Given a connected finite etale surjection `f:Y -> X`, with `X` smooth
projective connected over `C`, choose a connected finite etale Galois cover
`g:Z -> X` dominating it, using
[Stacks, Tag 03SF](https://stacks.math.columbia.edu/tag/03SF).
Both `Y` and `Z` are smooth projective: etaleness preserves smoothness over
`C`, and finite covers are proper with ample pullback from `X`
([Tag 0B5V](https://stacks.math.columbia.edu/tag/0B5V)).
This deduction needs no abelian hypothesis. Preservation of any stronger
property used to generate cycles is a separate question.

Do not presume that every `X` has a useful nontrivial finite etale cover.
For a target with trivial etale fundamental group, the connected cover
branch offers only the identity cover. A direct cycle construction remains
available as a route; merely taking `Y=X` provides no generation argument.

#### Optional worked subclass: elliptic-power-covered targets

For this example only, fix a complex elliptic curve `E`. Consider smooth
projective connected `X` admitting a finite etale surjection `f:A -> X`, where `A` is an abelian
variety isogenous to `E^n`, `n >= 1`. This is a geometric membership
condition, not the definition of the main target class or an assumption
that the desired Hodge classes are algebraic.
All statements in this paragraph concern classical geometry; their Lean
instances are not yet constructed.

By [Stacks, Tag 03SF](https://stacks.math.columbia.edu/tag/03SF), a connected
finite etale Galois cover `g:Z -> X` can dominate `A -> X`. The induced
`Z -> A` is finite etale. Choosing a point over the origin makes it an
isogeny of abelian varieties, by
[Milne, *Abelian Varieties*, Remark 15.3, printed p. 28](https://www.jmilne.org/math/xnotes/AVs.pdf).
Thus `Z` remains isogenous to `E^n`: this is the closure-stability deduction.
For a minimal Galois closure, identify its function field with the normal
closure of `C(A)/C(X)`; do not identify a field closure with the global
scheme construction without that comparison.

A construction of members starts with a finite free group action on `A`
and forms `X=A/G`; the quotient/torsor existence is covered by
[Stacks, Tag 07S7](https://stacks.math.columbia.edu/tag/07S7).
Smoothness and projectivity of the intended quotient must be established
in its geometric implementation. A small proposed example uses `A=E^2`
and a nonzero `t in E[2]`, with involution `(x,y) -> (x+t,-y)`.
Its square is the identity and a fixed point would force `t=0`, so the
action is free. This example is already Galois; it tests a nontranslation
action, not a nontrivial passage to Galois closure.

If the target is itself abelian, a connected finite etale cover is already
an isogeny and Galois; its translation deck action is trivial on rational
Betti cohomology. The broader quotient class is therefore the useful
setting for the later deck-action comparison. Do not impose that the full
deck group fixes the chosen origin on `Z`. Branched or merely generically
finite covers do not have the same closure-stability argument.

#### Separate upstairs generation from trace descent

For `f:Y -> X` as above, let `d=deg(f)>0` and fix a rational Hodge class
`alpha` on `X` in degree `2p`. Pullback preserves its Hodge type. The
construction obligation is to produce `z in CH^p(Y)_Q` geometrically and
prove `cl_Y(z)=f^*alpha`. Once this is proved, descend by

\[
 z_X=\frac1d f_*z,\qquad
 \operatorname{cl}_X(z_X)
   =\frac1d f_*\operatorname{cl}_Y(z)
   =\frac1d f_*f^*\alpha=\alpha.
\]

The precise consumers are cycle-class compatibility with proper pushforward
and the Betti degree/trace identity. The cohomological projection formula
and cycle compatibility are recorded in
[Stacks, Tag 0FHA, Lemma 45.9.1 and condition (C)(b)](https://stacks.math.columbia.edu/tag/0FHA).
[Tag 02RH](https://stacks.math.columbia.edu/tag/02RH) is the finite-locally-free
degree identity on **cycles**; it is not itself a Betti realization theorem.
The displayed argument is a deduction from the genuine geometric laws,
not a completed Lean instance obtained by citing them.

Neither Galois closure nor a projector is needed for this descent identity.
After closure, the deck average can express invariant descent, with its
geometric action proved separately. Algebraicity comes from the upstairs
cycle construction, not from the averaging identity. Only representatives
of `f^*Hdg^p(X)` are needed, where `Hdg^p(X)` denotes rational Hodge classes
in degree `2p`; generation of every Hodge class on `Y` is a stronger,
unnecessary requirement.

In the optional elliptic-power-covered subclass, the cited divisor-generation
theorem supplies `z` as a combination of products of divisors on `A`.
This does not establish divisor generation on `X` itself.
Neither this descent nor averaging proves injectivity of the cycle map or
generation of the entire Chow group. The example does not supply a
reduction of all smooth projective targets to that subclass.

#### Assessed checkpoint: geometric properties behind upstairs generation

The comparison below records a concrete non-abelian example alongside the
other candidates, without changing the main smooth-projective target or
the immediate boundary-ideal checkpoint. These are geometric mechanisms,
not alternative definitions of Hodge membership.

| Property or proposed mechanism | Cycle recipe and independent image calculation | Decision |
| --- | --- | --- |
| Finite etale cover, normality or a Galois action alone | Pullback, transfer and averaging transport classes but do not supply their algebraic representatives | Retain as supporting operations, not a generation criterion. |
| Upstairs isogenous to a power of one elliptic curve | Divisor products; the cited elliptic-power Hodge theorem calculates their image | Keep the optional abelian-covered example. Do not extend the theorem to arbitrary abelian varieties. |
| Upstairs is a projective bundle over a smooth projective curve or surface | Relative hyperplane powers applied to cycles from the base; the Hodge-compatible bundle formula computes every coefficient | Keep as an optional deferred example. Low-dimensional base cycles are known independently, and the bundle presentation survives finite etale covers; implementation is not the immediate checkpoint. |
| Algebraic correspondences from other understood sources | Push--pull actual source cycles along explicitly constructed correspondences | Retain as a generalization. An abstract splitting or the label "Abelian type" supplies neither the correspondence cycles nor the required image calculation. |

The acceptance target is that the Betti image of the explicitly constructed
cycles contains `f^*Hdg^p(X)`. This is the equation to **prove**, not a
geometric hypothesis to assume. With the full Chow group in place of the
constructed cycles, the existence of such representatives is equivalent
to algebraicity downstairs, using pullback and normalized pushforward.
Thus packaging that existence condition does not resolve the construction.
For a direct route, make the same comparison on `X` without an auxiliary cover.

The optional projective-bundle construction, its exact scope and its first
implementation lemma follow. This preserves the comparison/design work,
not a completed Lean geometric instantiation or a selected next task.

#### Optional deferred construction: projective bundles over low-dimensional bases

Fix a smooth projective connected complex variety `X`. Supply a connected
finite etale surjection `f:Y -> X` of degree `d>0` and a projective-bundle
presentation `pi:Y=P_S(V) -> S`, where `S` is smooth projective connected,
`s=dim(S)<=2`, and `V` is locally free of rank `r>=1`.
The diagram and its different relative dimensions are

\[
 X\ \xleftarrow{\ f\ }\ Y=\mathbf P_S(\mathcal V)
   \ \xrightarrow{\ \pi\ }\ S,
 \qquad \dim X=\dim Y=s+r-1.
\]

The finite etale map `f` has relative dimension zero; `pi` is smooth
projective of relative dimension `r-1`. It is not another finite cover.
Use the quotient convention
`P_S(V)=Proj_S(Sym V)`, with `pi^*V ->> O_Y(1)`, as in
[Stacks, Tag 01OA](https://stacks.math.columbia.edu/tag/01OA).
Write `xi_CH` for the first Chern class operation of `O_Y(1)` on Chow
groups, and `xi_B=c_1^B(O_Y(1))` for its Betti class of type `(1,1)`.

**Precise classical conclusion:** for every `0<=p<=s+r-1`, every rational
Hodge class on `X` is represented by the degree-normalized pushforward of
a sum of `xi_CH^j` applied to pullbacks of cycles on `S`. The following
is a deduction from the cited classical results, not a new Hodge case.

For `J_p={j : 0<=j<r and 0<=p-j<=s}`, the bundle formula gives a unique
decomposition, respecting Hodge types,

\[
 f^*\alpha=\sum_{j\in J_p}\xi_B^j\cup\pi^*\beta_j,
 \qquad \beta_j\in\operatorname{Hdg}^{p-j}(S).
\]

The Chow formula is [Stacks, Tag 02TX](https://stacks.math.columbia.edu/tag/02TX).
The same algebraic correspondences induce the motivic isomorphism in
[Tag 0FGQ](https://stacks.math.columbia.edu/tag/0FGQ); its Betti realization
gives the displayed decomposition. As Hodge structures, the summands of
`H_B^{2p}(Y)` are `H_B^{2(p-j)}(S)(-j)`. Thus the coefficients have type
`(p-j,p-j)`; an arbitrary rational vector-space splitting would not suffice.

The base representatives do not assume the desired conclusion for `X`:
in codimension zero use rational multiples of `[S]`; in codimension one
use divisors by [Lefschetz (1,1), Deligne section 2(iii)](https://www.claymath.org/wp-content/uploads/2022/06/hodge.pdf);
and, when `s=2`, in codimension two use rational multiples of a closed
point, whose class generates top rational cohomology. These exhaust the
nonzero base codimensions. Choose such `z_j` with `cl_S(z_j)=beta_j` and set

\[
 z_Y=\sum_{j\in J_p}\xi_{\mathrm{CH}}^j\cap\pi^*z_j,
 \qquad z_X=\frac1d f_*z_Y.
\]

The construction's comparison to prove in Lean is

\[
 \operatorname{cl}_Y(\xi_{\mathrm{CH}}^j\cap\pi^*z_j)
   =\xi_B^j\cup\pi^*\operatorname{cl}_S(z_j).
\]

Together with the independently computed decomposition and the trace
square above, this gives `cl_X(z_X)=alpha`. Only flat pullback and iteration
of this line-bundle Chern operation are needed for the upstairs recipe;
a full correspondence algebra, new projector, or injectivity of the Chow
bundle map is not required for the forward class-generation argument.
For a higher-dimensional base the same decomposition remains valid, but
its coefficient classes require another generation argument.

**Galois-closure stability.** By
[Stacks, Tag 0BUM, Proposition 58.15.2](https://stacks.math.columbia.edu/tag/0BUM)
and the simple connectedness of projective-space fibers
([SGA 1, Expose XI, Proposition 1.1](https://arxiv.org/pdf/math/0206203)),
`pi_1^et(Y) -> pi_1^et(S)` is an isomorphism. Hence each connected finite
etale `Z -> Y` is `Y x_S S' -> Y` for a connected finite etale `S' -> S`.
Applying this to a Galois closure of `Y -> X` gives
`Z = P_{S'}(V|_{S'})`, with `S'` smooth projective of the same dimension.
This is a deduction from cover equivalence and bundle base change.
It does not say that `X` is itself a projective bundle, or that the full
deck group over `X` preserves the chosen fibration or hyperplane class.
Those equivariance statements require separate proofs if consumed; trace
descent of the constructed cycles does not require them.

#### Lean feasibility for optional examples

This optional-example audit used Lean 4.24.0 and Mathlib
`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The later
[Lean 4.35 migration](working/0020-lean-4-35-migration.md) supersedes that
baseline; the table records the earlier source survey, not a new API audit.

| Available construction | Missing comparison for the cover route or optional examples |
| --- | --- |
| `WeierstrassCurve.Affine.CoordinateRing` and `quotientXYIdealEquiv` in Mathlib's `EllipticCurve/Affine/Point.lean`; projective point/group APIs | Actual proper elliptic **scheme**, affine-chart and point-at-infinity identifications, and comparison of the ring fraction field with the scheme function field |
| Actual `Proj`, `Proj.basicOpenIsoSpec`, and properness in `ProjectiveSpectrum/Scheme.lean`, `ProjectiveSpectrum/Basic.lean` and `ProjectiveSpectrum/Proper.lean` | Specialization to the chosen homogeneous equation and proof of its curve properties; these do not follow from the point/group API |
| Existing actual graded cycles, principal relations and rational Chow quotient | Numerical degree of a divisor on a proper curve and degree zero of principal divisors; existing support-degree theorems concern dimension grading instead |
| Mathlib singular chain/homology functors; the project's actual finite-split singular `H^0` cycle comparison | Complex point topology/analytic comparison, genuine positive-degree Betti cohomology and the point-class/Hodge normalization; these were not found as ready-made adapters in the pinned sources |
| Field `IntermediateField.normalClosure`; affine normalization and deck-action maps in `Boundary/Normalization/` | Global finite etale Galois closure and its comparison to the field closure; abelian/isogeny stability is an additional obligation only for that optional example |
| Closed-immersion Chow pushforward; finite-discrete `H^0` transfer; conditional `RationalDegreeTransfer` | Finite-cover Chow pushforward with norm compatibility, and positive-degree Betti transfer with the actual cycle-class square and degree law |

#### PB0. Optional deferred scheme checkpoint

The pinned audit found no ready relative `Proj`, `P_S(V)`, scheme-level
`O(1)`/Chern operation, or projective-bundle Betti adapter. Do not introduce
a structure whose fields simply assume those comparisons. If this example
is resumed, start with the local geometry of a trivial rank-two bundle over
an affine base:

\[
 \bigl(R[X_0,X_1]_{X_0}\bigr)_0\ \cong_R\ R[T],
 \qquad X_1/X_0\longmapsto T.
\]

**First bounded lemma:** construct this algebra equivalence for an arbitrary
commutative ring `R`, using the total-degree grading, and prove its values
on constants and `X_1/X_0`. Prove both inverse identities, rather than
supplying a ring isomorphism as an input. Compose it with the existing
`Proj.basicOpenIsoSpec` to identify the literal scheme chart
`D_+(X_0)` with `Spec R[T]`, including the structural map to `Spec R`.
The degree-zero ring's identification with `R` must be explicit.

Use `MvPolynomial.homogeneousSubmodule`, `MvPolynomial.gradedAlgebra`
in Mathlib's `RingTheory/MvPolynomial/Homogeneous.lean`, and
`HomogeneousLocalization.Away`/`Away.mk` in
`RingTheory/GradedAlgebra/HomogeneousLocalization.lean`. The chart consumer
is the projection of the trivial projective-line bundle; later consumers
are its local hyperplane equation, overlap maps, and gluing for nontrivial
bundles. This is not a reintroduction of an elliptic-curve seed.

The separate later obligations are actual bundle gluing and `O(1)`,
flat Chow pullback and its Chern operation, the positive-degree Betti/Hodge
bundle comparison and base classes, and finite-cover trace compatibility.
Finite etale cover equivalence is needed only for the Galois branch.
Keep literature inputs explicit at use sites until implemented; this
checkpoint adds no Lean assumptions or declarations.

**Optional worked-example sequence, if selected:** use `E,p=1`
as the seed, then test `E^2,p=1`, and build toward the abelian-covered
subclass. A concrete seed proposal is the projective Weierstrass cubic
`y^2 z = x^3 - x z^2`, with its origin `[0:1:0]`; this fixes a model for
that example's implementation without restricting the main setting.
This seed has complex multiplication: the automorphism
`[i]:(x,y) -> (-x,i*y)` supplies an additional graph divisor for the `E^2`
test. Do not use a factors-plus-diagonal-only list for this chosen model.

For this optional sequence, the first bounded **geometry** checkpoint is
the actual projective curve, its affine-coordinate-ring chart and origin
as a closed point/support.
Require literal scheme maps/isomorphisms. Separate this from the subsequent
principal-degree-zero and `cl(D)=deg(D)cl([0])` checkpoints. The latter
requires independently constructed `H_B^2` and Hodge data, not a renamed
copy of `Q`. If the projective curve adapter first needs calibration, use
the `P^1` two-chart construction and the actual identity
`div(t)=[0]-[infinity]`; record that detour explicitly.

The optional subclass track then proves the displayed trace-descent laws
and its upstairs divisor generation. Global Galois closure is a separately
scoped cover checkpoint, not a prerequisite for trace descent. Do not treat finite-cover
norm descent or all positive-degree Betti theory as one small checkpoint,
and do not introduce a new abstract package merely to store these missing laws.

### G1. Fix a target and a non-circular construction before expanding APIs

If the selected construction uses an auxiliary cover/family, distinguish it
from the prescribed target `X`. Specify the maps between them, their degrees,
properness, variance and cohomological action where needed. Name the actual
Chow groups, Betti groups and cycle map; define Hodge membership independently.
Specify a correspondence algebra only if the chosen construction uses it.
State whether the checkpoint proves a known case, a selected projector's
action, or generation on a named Hodge subspace.

For a prescribed-class claim, fix `(X,p,α)` before choosing geometric data.
Write either a direct construction of a cycle with class `α`, or a geometric
construction of the comparison in section 3, identifying the still-unproved
equations `θ(a_H) = α` and the action square. Defining the target action to be
the constructed action, choosing a cycle representative of `α` as an input,
or simply supplying an arbitrary `α`-dependent linear map does not pass.

For a marked construction, prefer a geometrically constructed linear map
`r_CH : E_H → CH^p(X)_ℚ`, followed by `θ = cl ∘ r_CH`. If a Betti-side map
is constructed independently, prove that it agrees with this composite.
Then `θ(a_H) = α` supplies the actual representative `r_CH(a_H)`.
Constructing such a map for an arbitrary supplied `θ` is not automatic;
the coverage equation must still be proved. Keep `E_H` optional if a direct
geometric cycle construction suffices. Reuse `RationalHodgeCycleClassModel`;
this ordering requires neither a new abstract package nor a full motivic
category before the first example.

When using Scholl's projector for B, use the existing arbitrary
group-algebra-idempotent route (`Correspondence/GroupAlgebraProjector.lean`),
not silently identify a
character projector with a subgroup average. An automorphism-group action
is not by itself a finite étale Galois cover. If the marked Galois route is
required, construct and compare its actual cover/torsor and selector data.

**G1 acceptance:** one geometric diagram with typed maps, one precise target
statement, its source-hypothesis checklist, and a finite list of missing
lemmas with named consumers. A projector-image theorem alone does not pass
the separate arbitrary-Hodge-class generation gate.

### L1--L3. Bounded additive-localization stream

**Completed at SP110.** These are now implemented auxiliary results on the
actual scheme-cycle and Chow maps. They control Chow lift ambiguity when
the selected construction needs a boundary. General localization is not
a prerequisite for every independent projector construction.

| Checkpoint | Exact result and reuse | Acceptance boundary |
| --- | --- | --- |
| L1. `Cycles/OpenClosedLocalization.lean` | **PROVED:** reduced closed complement and `range(i_*) = ker(j^*)` on raw and homogeneous cycles, using actual support/generic-point and coefficient identities. | Any coefficient semiring; actual restricted grading; no Noetherian or ambient reducedness premise. Instantiated by the actual complement, including empty/full opens and trivial coefficients. |
| L2. `Cycles/PrincipalRelationLifting.lean` | **PROVED:** open relation data lift through reduced closure and the inverse actual function-field equivalence; integral and rational relation spans map onto the open spans. | Carrier degree `m+1` and exact function-field variance retained. Data lifting needs no finiteness; relation spans retain target Noetherianity. No relation-preserving closure section is asserted. |
| L3. `Cycles/ChowLocalization.lean` | **PROVED:** correction by a lifted principal relation and L1 give integral/rational quotient kernel=image; SP63 supplies surjectivity. | Open and closed source finiteness derived from the Noetherian target. No injectivity of rationalization or closed Chow pushforward assumed. `ChowLocalization.ofOpenComplement` instantiates the existing two-lift consumer on these actual maps. |

After L3, stop generic expansion until G1 identifies the next consumer.
An adapter to `Inputs/ChowLocalization.lean` is appropriate only for these
exact maps and an identified use; do not add a blanket source instance or
another abstract quotient. Additive exactness is not multiplicativity of
correspondence restriction, and boundary support is not defect vanishing.

### G2--G4. Construct only what the selected geometry needs

**G2: actual cycle map and operations.** Construct the selected Chow--Betti
model: define the Betti class of actual cycles, prove it kills the existing
principal relations, descend to the existing Chow quotient, and prove its
image lies in the independently specified Hodge subspace. Add a
correspondence action or Tate-block detection only if the chosen route uses
it. Prove only the proper/flat/intersection/composition laws needed by the G1
diagram. Use the existing quotient and grading; any new operation must have
a named consumer. A graph-generated subalgebra result must not be presented
as a map on the full finite-étale span algebra without the additional proof.

**G3: optional chosen-projector and extension branch.** Compare three possible
mechanisms for the selected family, rather than require all three:

- construct the required Chow correspondence/projector directly;
- apply the precisely matched Abelian-type extension result to an existing
  Chow idempotent, with its realization comparison;
- use raw Chow lifting and separately prove a correction or vanishing of
  its idempotence defect.

Neither extension existence nor a cited realization theorem supplies the
inertia if-and-only-if in `CompactifiedSubgroupProjectorExtension`. Use an
appropriately weaker existing interface when sufficient. Cover extension,
deck-action extension and Chow-projector extension remain separate tasks.
Construct the desired action on the independently fixed target.

**G4: class coverage, then any generalization.** A direct cycle construction
can reach this checkpoint without G3. Prove that the geometric
construction works for each class in the selected Hodge subspace. A
universal conclusion additionally needs all codimensions and all smooth
projective complex targets, or a proved reduction covering them. No
reduction to Abelian-type geometry is currently available in this repository.
The stronger reverse Galois equivalence retains its separate replacement
or factorization obligation; it is not required for the forward implication.

Keep the minimal endpoint minimal: lower-left class extraction needs
detection and the marked action/class equations, not residual surjectivity
or idempotence. Those stronger conditions serve the full chosen-projector
conclusion. Do not force the residual map to be multiplicative: the proved
`MultiplicativeResidualRigidity` result forces its generated class to `-1`
when it is multiplicative and surjective, so that specialization cannot
provide variable-class coverage.

### Working and release rules

- Keep current planning and unresolved comparisons here and in `GAP_MAP.md`,
  not as editorial gap/status paragraphs in the manuscript. Reuse the one
  manuscript and existing notation; do not create a second active plan.
- Distinguish a cited mathematical theorem from its Lean implementation.
  Exact literature input packages stay explicit in the consuming theorem
  signatures until proved. No project axioms, `sorry` or `native_decide` in
  proved endpoints; preserve the intentional Challenge placeholders.
- Before implementation, record each candidate's first unsupported arrow.
  If an input merely restates class generation or the required action,
  return to G1 rather than count packaging as proof progress.
- Review new objects against the parity registry before adding wrappers.
  Promote a proved checkpoint only after the appropriate build, focused
  regressions, dependency/axiom checks and Lean--TeX comparison.
- **Next action:** prove compatibility of B4n's actual affine normalized
  covers, structural maps and marked refinements under localization and
  on overlaps. Then establish cocycle identities, gluing and the
  compatible global Galois action. The construction needs no
  Noetherianity premise and bypasses the proposed whole-source
  integral-closedness route; it does not establish that stronger result.
  B4j constructs the finite etale tensor
  source and its actual integral/generic evaluations, with generic
  surjectivity and quotient identification proved from normal closure.
  B4i has removed the separately
  supplied second finite normal algebra and constructs the existing cover
  from an actual affine inverse image and its marked generic extension.
  Normal stalks from smooth geometry and the global finite etale Galois
  refinement remain separate tasks. B4d already derives the finite/etale affine rings
  from a supplied finite morphism and proves the normalization
  identification over the original base. Full visibility is constructed on this branch,
  not added to every `NormalizedCover`. Retain nonempty-boundary geometry
  as an alternative if needed. Preserve PB0 and the abelian examples as
  optional deferred work, with the general smooth-projective target unchanged.
  SP110 completes the separate bounded L1--L3 localization stream and its
  actual two-lift boundary consumer. No new
  geometric family is implemented or universal reduction asserted here.

## 1. Fix the target before choosing a cover

For a smooth projective complex variety \(X\) and codimension \(p\), put
\(A=\mathrm{CH}^p(X)_{\mathbb Q}\), \(V=H^{2p}(X,\mathbb Q)\), and let
\(V_{\mathrm{Hdg}}\) be the inverse image of \(H^{p,p}(X)\) under
complexification. The intended statement is

\[
  \mathrm{HC}_{\mathbb Q}(X,p):\quad
  \forall\alpha\in V_{\mathrm{Hdg}},\quad
  \exists z\in A,\quad \operatorname{cl}(z)=\alpha.
\]

Hodge membership is specified independently of the cycle-class image.
Write \(\mathscr H=(A,V,V_{\mathrm{Hdg}},\operatorname{cl})\) for these data.
`RationalHodgeCycleClassModel` and `RationalHodgeConjectureAt` in
[`HodgeClasses.lean`](../HodgeConjecture/Realization/HodgeClasses.lean)
record this logical shape. To get the classical universal conjecture, the
family index must cover all smooth projective complex varieties, all
codimensions must be included, and the supplied models must be their actual
geometric data. Those general instances are not constructed here.

## 2. The equivalence already proved in Lean

Fix a rational algebra \(\Gamma\) and action
\(\rho:\Gamma\to\operatorname{End}_{\mathbb Q}(\mathbb Q\oplus V)\).
Geometrically, the marked rational line has Tate type \(\mathbb Q(-p)\);
Lean's block calculation uses its underlying rational module. The required
graded/twisted Chow realization and variance conventions must be justified
in a general instance, not inferred from the block notation.

Define \(P_\alpha(t,x)=(t,t\alpha)\) and
\(d_{\mathrm{ll}}(T)=\operatorname{pr}_V(T(1,0))\). Supply:

- **Construction** \(C:A\to\Gamma\), with \(C(z)^2=C(z)\) and
  \(\rho(C(z))=P_{\operatorname{cl}(z)}\). This is a function, not a
  claimed linear map: its formula includes the marked identity block.
- **Detection** \(D:\Gamma\to_{\mathbb Q} A\), with
  \(\operatorname{cl}(D(\gamma))=d_{\mathrm{ll}}(\rho(\gamma))\).

Then the checked bridge is

\[
  \mathrm{HC}_{\mathbb Q}(\mathscr H)
  \quad\Longleftrightarrow\quad
  \forall\alpha\in V_{\mathrm{Hdg}},\quad
  \exists\Pi\in\Gamma,\quad \Pi^2=\Pi,\quad\rho(\Pi)=P_\alpha.
\]

The forward direction takes \(\Pi=C(z)\) from a cycle representative.
The reverse direction takes \(z=D(\Pi)\). Thus construction is needed for
the forward reformulation; detection alone suffices to turn independently
constructed lifts into the Hodge conclusion. Idempotence of \(P_\alpha\)
holds for every vector and does not itself construct an algebraic lift.

Equivalently, for \(\mathcal U=\mathbb Q\times\mathbb Q\) and
\(\varphi_e(r,s)=re+s(1-e)\), require an idempotent \(\Pi\) with
\(\rho\circ\varphi_\Pi=\varphi_{P_\alpha}\). This is the same target,
not an additional conjecture.

The exact declarations are
`rationalHodgeConjectureAt_iff_everyHodgeClassHasGraphProjectorLift` and
`rationalHodgeConjectureAt_iff_everyHodgeClassHasPalomarTargetSquare` in
[`TateGraphProjector.lean`](../HodgeConjecture/Realization/Chow/TateGraphProjector.lean).
The Hodge-morphism presentation additionally uses
`ClassGraphProjectorHodgeCompatibility`; it is unnecessary when membership
in the independently specified Hodge subspace is used directly.

## 3. Minimal marked route to a prescribed class

Fix \(\alpha\) first. For a marked augmented algebra with selector \(q_H\),
residual ideal \(E_H\), and \(a_H=q_H-1\), seek actual geometric data
\(\Pi\in\Gamma\), \(\theta:E_H\to_{\mathbb Q}V\) satisfying

\[
  \theta(a_H)=\alpha,\qquad
  \rho(\Pi)\Theta=\Theta P_{a_H},\qquad
  \Theta=\operatorname{id}_{\mathbb Q}\oplus\theta.
\]

Evaluating at \((1,0)\) gives the entire needed implication:

\[
  \operatorname{cl}(D(\Pi))
    =d_{\mathrm{ll}}(\rho(\Pi))
    =\theta(a_H)=\alpha.
\]

The operator lemma is
`MarkedProjectorActionComparison.lowerLeftClass_action_eq_generatedClass`;
the Chow bridge is `cycleClass_decode_eq_generatedClass`, with detection
explicit in its signature, both
in [`MarkedAugmentedRealization.lean`](../HodgeConjecture/Realization/Chow/MarkedAugmentedRealization.lean).
This lower-left conclusion does not need surjectivity or idempotence.
Idempotence of \(\Pi\) and surjectivity of \(\theta\) additionally give
the full graph-projector lift and the universal-algebra target square.
Do not impose these stronger requirements just to extract one cycle class.

The marked proof spine follows one chosen algebraic projector \(\Pi\) for
each prescribed \(\alpha\), with its extension data retained:

| Conclusion | Inputs beyond the marked comparison and prescribed-class equality | Lean location |
| --- | --- | --- |
| A cycle \(z=D(\Pi)\) with \(\operatorname{cl}(z)=\alpha\) | Detection | Core `cycleClass_decode_eq_generatedClass` |
| The chosen \(\Pi\) as a full graph lift | Its idempotence and residual surjectivity for this cancellation proof | Core `toAlgebraicProjectorLift`; extension specialization uses \(\Pi=\Pi_x\) for the chosen witness \(x\) |
| Reverse implication from the Hodge target to the existing marked Galois coverage | Construction and the named replacement hypothesis | `classDependentMarkedGaloisSelectorCoverage_of_everyHodgeClassHasGraphProjectorLift` |

The projector-lift conclusion keeps exactly the chosen element. Its
extension data and witness \(x\) must remain available separately, since
an ordinary `AlgebraicProjectorLift` does not store them. A genuine geometric
extension instance remains to be constructed in the general setting.
Construction \(C\) is retained for the Hodge-to-graph direction of the
equivalence, not as a second projector in the marked construction.

The Galois replacement hypothesis asserts existence of some structured
witness for the same class, not equality with a particular input projector.
It is not an identity-preserving conversion. The full Galois equivalence
therefore retains an additional obligation beyond the graph equivalence.

The chosen algebra, maps, and action square must come from geometry. In
particular, choosing a Chow representative of \(\alpha\) to build them
would assume the desired conclusion. If a geometric factorization
\(\theta=\operatorname{cl}\circ r_{\mathrm{CH}}\) is constructed and
\(\theta(a_H)=\alpha\) is proved, then \(r_{\mathrm{CH}}(a_H)\) already
is the requested cycle; no further operator argument is necessary.

## 4. Where actual construction is missing

| Obligation | Present status | Exact task |
| --- | --- | --- |
| Genuine target and block detection | Constructed for finite split degree zero | Construct the general geometric model, correspondence action, and detection law; construct the encoding for the full equivalence |
| Class-dependent geometric generation | Canonical marked example gives \(-\operatorname{cl}[Z_I]\) | For a prescribed Hodge \(\alpha\), build genuine data and prove \(\theta(a_H)=\alpha\), without assuming its algebraicity |
| Geometric action comparison | Constructed for that finite split example | Prove the displayed action square for the newly constructed data |
| Extension, when the chosen construction needs a boundary | Local fixed-ring results and conditional input consumers; actual graph/cycle geometry and surjective integral/rational Chow restriction | Follow G1/G3 for the selected family: prove the needed extension and action comparisons. L1--L3 supply additive localization for a boundary-lifting route; direct graph projectors or a matched motivic extension can use a different dependency path. |
| All-class and universal quantifiers | Abstract schemas only beyond the finite case | Make the construction work for every prescribed class in every intended geometric model |

The finite split target itself has graph lifts for every degree-zero class;
the canonical marked Galois construction is the narrower fixed-class result.
Its residual map is an actual equivalence, not a lossy projection.

The commutative-algebra localization branch concerns local rings, fixed
rings, and inertia. It feeds the extension obligation only after the geometric
comparison and global extension hypotheses have been justified. For a raw
lift \(\Pi_0\) of a generic idempotent, Chow localization places
\(\Pi_0^2-\Pi_0\) in a boundary image, given a separately justified
algebra restriction and exactness for that same map. Boundary support is
not defect vanishing.
Neither conclusion supplies the prescribed-class action square by itself.

The stronger existing Galois coverage schemas retain additional extension
data. Their converses require named replacement/factorization hypotheses.
Those hypotheses are not needed for the forward Hodge implication and are
not part of the basic graph-projector equivalence.

## 5. Bench and earlier validation

The standalone matrix-restriction diagnostic is preserved on the
[object bench](bench/README.md), outside active imports and manuscript claims.
It is not an obstruction assumed by this sketch. No choice of \(\Gamma\)
as a full matrix algebra, and no ambient restriction to commutative sheets,
is required by the core action comparison. Actual finite Chow matrix
coordinates remain where their verified constructions use them.

At the preceding bench/reorganization checkpoint, the full Lean build,
all 100 active axiom reports, the proof-dependency
audit, and the single manuscript PDF build passed after the bench move.
The two chosen-projector regression checks retain the original element and
its supplied restriction law; the auxiliary bench source also checks
separately. These checks concern the statements and their placement, not
geometric instances of the obligations in the table above.

## 6. Construction inventory and detailed dependencies

Keep the existing target equivalence fixed. The correspondence route below
works toward its geometric instance, with one chosen projector for each
prescribed class; a direct Chow--Betti class construction need not use that
route. The closed-graph/restriction checkpoint is constructed at scheme
level, and integral graph generators now have finite-cycle and
open-restriction maps.
Their composition intersection and image are identified as actual schemes;
integral fundamental multiplicity is computed over the ambient stalk.
The class-generation theorem is a separate mathematical obligation and must
be developed alongside that infrastructure.
The operative next actions and family-selection gate are in section 0;
the dated checkpoints below document how the existing objects were built.

1. **Closed graph subschemes and open restriction: scheme-level checkpoint
   constructed.** For a separated structural morphism,
   [`GraphSubscheme.lean`](../HodgeConjecture/Correspondence/GraphSubscheme.lean)
   constructs `graphMorphism`, its kernel `graphIdeal`, and
   `graphSubschemeIso`. The graph is a closed immersion and hence proper as
   a morphism to the relative product. Given an actual finite étale
   extension `E` over an open \(j:U\hookrightarrow S\), with inclusion
   \(\iota:Y\to\bar Y\),
   [`GraphRestriction.lean`](../HodgeConjecture/Boundary/GraphRestriction.lean)
   constructs the open pair inclusion \(\iota^{(2)}\), proves
   `graphRestriction_isPullback`, and proves the actual ideal equality
   \[
     \mathcal I_{\sigma_U}
       =(\iota^{(2)})^*\mathcal I_\sigma
   \]
   in `graphIdeal_restriction`, where \(\sigma_U=E.\mathrm{restriction}(\sigma)\).
   Here the graph morphism is \(g_\sigma=(\mathrm{id},\sigma)\), its closed
   subscheme is \(\operatorname{Gr}(\sigma)\), and \(\mathcal I_\sigma\)
   is its defining ideal; inverse image is `IdealSheafData.comap`.
   Restricting an already extended automorphism needs no
   `DeckExtensionHypothesis`. The corollary `graphIdeal_liftDeckAction`
   uses that explicit hypothesis only to lift a prescribed original action.
   **Established:** actual schemes, closed immersions, and scheme-theoretic
   base change, without finite point labels. Constructing the extension in
   the intended geometric application remains a separate input obligation.

2. **Cycle assembly and open restriction, then the correspondence algebra.**
   `Cycles/Basic.lean` defines finite, ungraded cycles on actual integral
   ideal-sheaf subschemes; the earlier finite split cycle types reuse this
   definition. `Cycles/OpenRestriction.lean` restricts each integral
   generator by actual ideal-sheaf inverse image, returning zero for an
   empty intersection. A nonempty inverse image is proved integral.
   `Correspondence/GraphCycles.lean` makes an integral source's closed graph
   into such a generator, proves its dimension agrees with the source via
   the graph isomorphism, and linearly assembles rational graph sums.
   `Boundary/GraphCycleRestriction.lean` connects these constructions to
   the supplied extension: restriction commutes with graph-cycle assembly
   and with the induced rational deck-group map. The nonempty original
   cover is integral because it is open in the integral extended cover.
   These are cycle-level statements, not a Chow algebra or its realization.

   **Remaining correspondence-layer obligation:** the general dimension
   functions, actual integral/rational Chow quotients and open maps are now
   constructed below. For the theory selected at G1, prove diagonal,
   composition, and multiplicative restriction compatibility using its
   required geometric operations. Specify the admissible relative or support-controlled
   algebra on which restriction is multiplicative; do not assume this for
   every absolute correspondence. Aim to instantiate
   `CompactifiedDeckGraphComparison` in
   [`CompactifiedGraphProjector.lean`](../HodgeConjecture/Boundary/CompactifiedGraphProjector.lean).
   Its current fields require cycle maps on the indicated full finite-étale
   span algebras; a graph-generator construction alone must not be reported
   as an instance of that stronger interface. **Acceptance:** actual cycle
   maps and a proved restriction square on the stated source, yielding
   idempotence of the chosen group-algebra image. If the graph route cannot
   be realized, separately assess raw closure and defect correction;
   boundary support alone is insufficient.

   Retain the raw cycle module beneath the constructed homogeneous
   submodules for a supplied dimension function. An open subset need not
   preserve absolute Krull dimension; the proved grading uses the literal
   restricted function instead. Graphs with nonintegral carriers also need actual
   component cycles and multiplicities, not an assumed coefficient-one
   formula. In particular, finite étaleness alone does not make the base or
   cover reduced. The cycle-restriction proof introduces neither a Chow
   quotient by chosen equations nor an assumed convolution law.

   **Scheme-theoretic composition checkpoint:**
   `Correspondence/GraphComposition.lean` realizes the relative triple
   product as the fiber product of the two relative pairs over their middle
   coordinate. The actual ideal
   \[
     \mathcal J_{\sigma,\tau}
       =p_{12}^*\mathcal I_\tau+p_{23}^*\mathcal I_\sigma
   \]
   defines an intersection isomorphic to the source by
   \(y\mapsto(y,\tau y,\sigma(\tau y))\). Its first/last projection
   is isomorphic onto \(\operatorname{Gr}(\sigma\tau)\), with equality
   of scheme-theoretic image ideals. Only separatedness is used; no
   commutativity of the deck group is assumed.
   `Cycles/IntegralMultiplicity.lean` separately proves that an integral
   closed subscheme has generic stalk length one over the **ambient** stalk,
   using its actual closed-immersion stalk map. This is the coefficient in
   the integral fundamental cycle, not a Chow intersection multiplicity law.

   **Graph-slice cycle pull–push checkpoint:** `Cycles/ClosedImmersionPushforward.lean`
   constructs actual integral image supports and degree-one image cycles;
   the global closed-immersion map is linear and functorial. The generic
   residue-degree proof is now canonical in `Cycles/ResidueDegree.lean`,
   with the older split-point name retained as an adapter. For
   \(W=Y\times_S Y\), `Correspondence/GraphSlice.lean` constructs
   \(s_\tau:W\to T\), \((y,z)\mapsto(y,\tau y,z)\), identifies its
   image with \(p_{12}^{-1}\operatorname{Gr}(\tau)\), and proves that
   \(u_\tau=p_{23}s_\tau\) is the pair isomorphism \((\tau,\mathrm{id})\).
   The actual cycle maps in `GraphCycleComposition.lean` satisfy
   \[
     \mathsf R_\tau[\operatorname{Gr}(\sigma)]
       =[\operatorname{Gr}(\sigma\tau)],\qquad
     \mathsf K_\tau[\operatorname{Gr}(\sigma)]=[Z_{\sigma,\tau}],
   \]
   where \(\mathsf R_\tau=u_\tau^*{}_{\mathrm{cyc}}\) and
   \(\mathsf K_\tau=s_{\tau,*\mathrm{cyc}}\mathsf R_\tau\).
   The supportwise outer image of \([Z_{\sigma,\tau}]\) is
   \([\operatorname{Gr}(\sigma\tau)]\), with its actual residue degree one.
   The first two maps extend linearly. No integral generator is assigned
   to either possibly reducible inverse-image graph subscheme.
   Étaleness makes these graph and slice inclusions open as well as closed.

   **Structural-base comparison checkpoint (A11s / SP34):** for
   \(p:Y\to S\), \(b:S\to B\), \(r=b\circ p\),
   `DeckBaseChange.lean` retains the actual automorphism through an
   injective group homomorphism, denoted \(\sigma\mapsto\bar\sigma\).
   `RelativeProductComparison.lean` constructs closed pair and triple
   inclusions \(\kappa_2:W_p\to W_r\), \(\kappa_3:T_p\to T_r\)
   when \(b\) is separated. `GraphBaseComparison.lean` proves actual
   morphism, graph-image, and intersection-image compatibility.
   `GraphCycleBaseComparison.lean` proves
   \[
     \kappa_{2,*\mathrm{cyc}}[\operatorname{Gr}_p(\sigma)]
        =[\operatorname{Gr}_r(\bar\sigma)],\qquad
     \kappa_{3,*\mathrm{cyc}}[Z^p_{\sigma,\tau}]
        =[Z^r_{\bar\sigma,\bar\tau}],
   \]
   with separated \(p,b\) and integral \(Y\), including the rational
   weighted graph-assembly square. On all finite cycles the comparison
   pushforwards also intertwine \(\mathsf R\) and \(\mathsf K\),
   without an integrality premise. `Cycles/IsomorphismTransport.lean`
   proves this through genuine isomorphism pullback and inverse closed
   pushforward. For \(B=\operatorname{Spec}k\), the destination pair
   and triple are the absolute products; their cycle comparison is now
   constructed, not merely a proposed identification.

   **Local coefficient checkpoint (A11t / SP35):** `Cycles/LocalOrder.lean`
   uses the existing quotient-length order on fraction fields, restricted
   to units, to obtain signed integers. It proves finite quotient lengths,
   numerator-minus-denominator, product/inverse laws, and vanishing for
   local units. `LocalOrderTransport.lean` proves ring/field-isomorphism
   invariance. `FunctionFieldTransport.lean` constructs the actual
   contravariant function-field map of a scheme isomorphism and its square
   with each stalk map. `SchemeLocalOrder.lean` constructs the point index
   \(\operatorname{DivPt}(X)=\{x:\dim\mathcal O_{X,x}=1\}\), including
   points obtained from height-one primes in an affine chart, and proves
   \(\operatorname{ord}_x(e^*f)=\operatorname{ord}_{e_1(x)}(f)\).
   The scheme-order construction needs integral locally Noetherian schemes,
   not normality or DVRs. This checkpoint proves the actual local
   coefficients; the principal-divisor cycle is assembled in A11w / SP38.

   **Closed support checkpoint (A11u / SP36):** `Cycles/PointSupport.lean`
   constructs the actual reduced closure \(Z_x\) of every scheme point,
   with inverse \(\xi_Z=\iota_Z(\eta_Z)\) on the existing integral
   ideal-sheaf subschemes. `SupportCodimension.lean` identifies chain
   codimension with the dimension of the actual local ring.
   `DivisorSupport.lean` restricts the equivalence to
   \(\operatorname{DivPt}(X)\simeq\operatorname{PrimeDiv}(X)\), where
   prime divisors are a subtype of the existing cycle generators.
   Its isomorphism transport is proved equal to the existing ideal-sheaf
   image, and the signed local-order comparison holds on these supports.
   This identification needs no integral or Noetherian ambient hypothesis;
   the local coefficients retain their integral locally Noetherian domain.

   **Finiteness checkpoint (A11v / SP37):** `Cycles/HeightOneFiniteness.lean`
   proves that height-one primes containing a nonzero element are minimal
   over its principal ideal and form a finite set in a Noetherian domain
   of arbitrary dimension. `RationalFunctionPresentation.lean` expresses
   each actual rational function by nonzero sections on any nonempty affine
   chart and proves that its coefficient vanishes where both germs are
   units. `DivisorFiniteness.lean` gives a finite affine bound and uses the
   generic-point/open-set equivalence to prove local finiteness of the
   actual closed supports. Quasi-compactness then gives finite support in
   both the existing point and prime-divisor presentations. No normality,
   properness, or finiteness of the whole prime-divisor index is assumed.

   **Principal-divisor checkpoint (A11w / SP38):**
   `Cycles/PrincipalDivisor.lean` assembles the finite sum in the existing
   `Cycles X ℤ`, with the existing local order at prime divisors and zero
   elsewhere. It proves its exact support and product/inverse/quotient
   laws, and bundles the multiplicative-to-additive homomorphism.
   `IsomorphismTransport.lean` identifies the existing pushforward with
   reindexing through actual image supports. `PrincipalDivisorTransport.lean`
   proves both pushforward and existing open-restriction identities through
   a scheme isomorphism and its actual contravariant function-field map.
   Integral locally Noetherian quasi-compact hypotheses are explicit;
   no relation package or new cycle module is supplied.

   **Dimension-function checkpoint (A11x / SP39):**
   `Cycles/DimensionFunction.lean` retains both conditions of the standard
   dimension-function definition on actual points. Support degree is
   \(\delta(\xi_Z)\); prime codimension implies immediate specialization
   and hence degree \(\delta(\eta)-1\).
   `DimensionFunctionRestriction.lean` constructs actual closed-immersion
   restriction and proves degree agreement with the actual closed image.
   `CycleDegree.lean` selects homogeneous submodules of the existing cycles,
   not another free module. `PrincipalDivisorDegree.lean` proves the
   principal cycle homogeneous and shows that pushing from an integral
   closed carrier \(W\) gives ambient degree \(\deg_\delta(W)-1\).
   Only that carrier needs local Noetherianity and quasi-compactness;
   the ambient scheme need not be integral. The dimension function remains
   an explicit parameter, not a theorem of existence for every scheme.

   **Principal-relation checkpoint (A11y / SP40):** on Noetherian schemes
   with an explicit dimension function, `PrincipalRelations.lean`
   generates relations from actual degree-\(n+1\) integral carriers
   and their function-field units. Span membership is equivalent to an
   unweighted finite sum of actual ambient principal cycles, using powers
   to absorb integer coefficients. Locally finite **carrier** families
   are finite on the chosen quasi-compact domain, even when their
   principal cycles vanish, so the finite relation convention matches
   the source. The resulting quotient is \(\mathrm{CH}_n^\delta\).
   `PrincipalDivisorImage.lean` transports each principal image through
   the actual closed support-to-image function-field isomorphism;
   `GradedPushforward.lean` restricts the existing geometric cycle map.
   `ChowPushforward.lean` proves generator and submodule preservation,
   then quotient descent, the representative square and identity/composition.
   `ChowIsomorphism.lean` gives the actual quotient isomorphism, whose
   inverse on cycles is the existing open restriction along the isomorphism.
   Actual dimension-function restriction discharges the degree comparison;
   no freely chosen relation submodule or relation-preservation premise is used.

   **Geometric-dimension checkpoint (A11z / SP41):**
   `SupportDimension.lean` proves that an actual integral carrier has
   dimension equal to the height of its ambient generic point. On a
   finite-dimensional scheme, point-closure height is a finite integer
   and strictly increases along proper generization.
   `FiniteTypeDimension.lean` proves a finite polynomial-presentation
   bound and finite dimension for finite-type algebras over a field;
   `FiniteTypeSchemeDimension.lean` extends this to actual finite-type
   schemes using a finite affine subcover and the stalk-isomorphism
   comparison for point coheight. Neither an exact polynomial dimension
   formula nor a dimension-function law is assumed.
   `LowDimensionalDimensionFunction.lean` constructs the actual
   \(\delta_X(x)=\dim\overline{\{x\}}\) when \(\dim X\leq1\),
   proving both laws from the dimension bound and identifying the existing
   support degree with actual carrier dimension. The affine-line example
   has dimension one, generic-point degree one and origin degree zero.
   This supplies a genuine bounded grading instance for SP40, not the
   general finite-type dimension-function construction.

   **Affine-dimension checkpoint (A11aa / SP42):**
   `TranscendenceDegreeDrop.lean` proves strict drop under actual
   noninjective surjections of domains with finite transcendence degree.
   Applied to prime quotients, this gives a prime-chain upper bound.
   `IntegralDimension.lean` proves dimension invariance using actual
   contraction and chain lifting; `NormalizationDimension.lean` uses
   Noether normalization and the proved polynomial lower bound for the
   independent opposite inequality. `AffineDimension.lean` therefore
   proves \(\dim A=\operatorname{trdeg}_k\operatorname{Frac}(A)\)
   for finite-type domains, and the sharp field-polynomial dimension
   formula. `AffineSupportDimension.lean` identifies the dimension of
   the existing actual reduced carrier of a point of
   \(\operatorname{Spec}A\) with \(\operatorname{trdeg}_k\kappa(p)\),
   where \(\kappa(p)\) is the actual prime-localization residue field.
   This last result allows reducible ambient algebras and also identifies
   the integer scheme-point height. No immediate-specialization law or
   dimension-function package is supplied as a hypothesis.

   **Polynomial-local checkpoint (A11ab / SP43):**
   `PolynomialPrimeHeight.lean` constructs prime extension along the actual
   constant-polynomial map, proves contraction recovers the original prime,
   and proves the extended contraction is strictly below any maximal ideal.
   This gives \(\operatorname{ht}(m\cap R)+1\leq\operatorname{ht}(m)\)
   for every commutative ring. `PolynomialMaximalHeight.lean` combines
   Jacobson maximal contraction, variable induction and SP42's independent
   upper bound to prove
   \(\operatorname{ht}(m)=\dim k[T_1,\ldots,T_n]_m=n\) for every maximal
   ideal over any field, including \(n=0\). No rational-point assumption is
   needed. `PolynomialClosedPointDimension.lean` identifies the actual
   closed-point stalk dimension and scheme-point coheight with \(n\).
   This is not the closed carrier's dimension, which is zero, and does not
   claim regularity, generators or uniform saturated-chain lengths.

   **Normal-base/local-dimension checkpoint (A11ac / SP44):**
   `IntegralIdealPolynomial.lean` constructs ideal-controlled monic
   annihilators in any integral algebra, using an actual finite integral
   subalgebra. `MonicPrimeCoefficients.lean` controls monic-divisor
   coefficients after reduction modulo a prime and scalar substitution.
   `NormalGoingDown.lean` uses actual minimal polynomials to prove
   cancellation, then constructs a prime below the prescribed terminal
   prime. Thus integral injections of domains over an integrally closed
   base have going down, with no separability, Noetherianity or
   target-normality premise and no assumed going-down input.
   `NormalizationLocalDimension.lean` reuses the existing going-down
   height bound and integral incomparability to compare actual heights.
   Polynomial-base normality and SP43's maximal heights give
   \(\operatorname{ht}(m)=s\) through an actual polynomial normalization.
   Every finite-type domain therefore satisfies
   \(\dim A_m=\dim A=\operatorname{trdeg}_k\operatorname{Frac}(A)\)
   at every maximal ideal. `AffineClosedPointDimension.lean` identifies
   actual closed-point stalk dimensions and scheme-point coheights.
   Neither normality of \(A\) nor rationality of the closed point is needed.
   Integrality of the selected local-ring map is not assumed.

   **Residue-localization checkpoint (A11ad / SP45):**
   `ResidueNormalizationLift.lean` lifts an actual polynomial normalization
   of \(B/q\) through the quotient map, with an exact commuting square
   and denominators disjoint from \(q\). `GenericFiberAlgebra.lean`
   constructs the canonical \(K=\operatorname{Frac}(P)\)-algebra on
   \(B'=f(P\setminus\{0\})^{-1}B\), with scalar compatibility and
   finite type from the actual localization pushout.
   `ResidueLocalization.lean` proves the extended prime \(q'\) maximal
   via the actual localized quotient field and its exact kernel. It also
   proves contraction to \(q\) and unchanged height; these comparisons
   do not need integrality. `ResidueNormalizationLocalization.lean`
   supplies the full existential construction for any finite-type algebra,
   without requiring the ambient ring to be a domain. For domain \(B\),
   SP44 further gives \(\operatorname{ht}_B(q)=\operatorname{trdeg}_K B'\).
   Integrality concerns \(P\to B/q\), not the lifted \(P\to B\).

   **Original-field prime-formula checkpoint (A11ae / SP46):**
   `LocalizationTranscendenceDegree.lean` proves full cardinal invariance
   under actual domain localization, with universe-general and numeric
   forms and no finite-type assumption. `AffinePrimeDimension.lean`
   combines that comparison with the canonical polynomial fraction-field
   tower to prove \(n+\operatorname{trdeg}_K B'=\operatorname{trdeg}_k B\).
   The rational function field's finite transcendence degree comes from \(n\), not
   from a false finite-type hypothesis over \(k\). SP45 and the actual
   quotient normalization now give
   \(\operatorname{ht}_B(q)+\operatorname{trdeg}_k(B/q)=\operatorname{trdeg}_k B\)
   for every prime of a finite-type domain. Ordinary height, the actual
   prime-localization residue field, quotient dimension, and the actual
   local-ring formula \(\dim B_q+\dim(B/q)=\dim B\) are also proved.
   No normality, rationality, characteristic-zero or maximality premise
   is added. The domain condition on this global formula is explicit.

   **Consecutive-prime checkpoint (A11af / SP47):**
   `PrimeQuotientCover.lean` transports a prime-spectrum cover
   \(p\lessdot q\) through the actual quotient correspondence,
   proving \(0\lessdot q/p\) and \(\operatorname{ht}_{B/p}(q/p)=1\)
   over any commutative ring. No domain or Noetherianity of \(B\)
   is assumed, and the cover is not taken in the full ideal lattice.
   `ConsecutivePrimeDimension.lean` applies SP46 to \(B/p\) and the
   actual double-quotient \(k\)-algebra equivalence, giving
   \(\operatorname{trdeg}_k(B/q)+1=\operatorname{trdeg}_k(B/p)\).
   The actual prime-residue-field and quotient-dimension versions are
   also proved. This works for reducible or nonreduced finite-type
   algebras, without asserting an ambient stalk-dimension increment.

   **Affine dimension-function checkpoint (A11ag / SP48):**
   `AffineDimensionFunction.lean` combines strict prime-residue degree drop,
   SP47 and the reused `specPointOrderIso` into the existing dimension-function
   structure on literal \(\operatorname{Spec}A\). Both laws are proved,
   and its value equals actual finite point-closure dimension.
   `AffineSchemeDimensionFunction.lean` extracts the finite-type sections
   algebra from an actual affine structural morphism
   \(p:X\to\operatorname{Spec}k\) and transports through `X.isoSpec`
   using existing closed-immersion restriction. Its function is literally
   integer point height. No separate sections algebra or grading-law input
   is required. The actual support-degree and fundamental-cycle membership
   tests identify geometric dimension, also on reducible or nonreduced
   ambient affine schemes and without a dimension-at-most-one bound.

   **Structural residue-field checkpoint (A11ah / SP49):**
   `StructuralResidueField.lean` derives the base action on the actual
   scheme residue field by pulling back and evaluating global constants.
   The action is independently defined and locally installed. Naturality
   proves that actual residue maps are base-algebra maps; actual open
   immersions give base-algebra equivalences. `AffineResidueField.lean`
   constructs the stalk-induced comparison with `Ideal.ResidueField`,
   proves its equality on every \(A\)-constant, and upgrades it to an
   algebra equivalence over any commutative base. Over a field,
   `AffineResidueFieldDimension.lean` preserves full transcendence degree,
   proves its finiteness for a finite-type ambient algebra, and identifies
   the existing literal-spectrum dimension function with actual scheme
   residue degree. It also proves full-cardinal invariance under arbitrary
   open immersions. No finite-type hypothesis on residue fields is asserted.

   **Structural affine-value checkpoint (A11ai / SP50):**
   `AffineSchemeResidueDegree.lean` proves finite structural residue degree
   on every actual affine \(X\) with locally finite-type \(p\) and
   identifies it with the existing `ofAffineLocallyOfFiniteType` value.
   The proof extracts the actual finite-type sections algebra, retains
   the spectrum-morphism equality and checks the composite with
   `X.isoSpec.hom` is the original \(p\). Thus SP49 transports the
   actual structural action, not just the field carrier. The existing
   `point_height_iso` is exposed unchanged and reused. No second dimension
   function or preinstalled sections algebra is introduced. The affine
   values agree under every open immersion between affine schemes over
   this field, using the pulled-back source structural map.

   **Chartwise value checkpoint (A11aj / SP51):**
   `ChartResidueDegree.lean` proves finite structural residue degree at
   every point of an arbitrary locally finite-type \(k\)-scheme using
   one actual affine chart. Neither ambient affineness, quasi-compactness,
   a finite subcover nor a global dimension bound is required. For any
   affine open chart, its existing dimension value equals the actual
   structural residue degree at its ambient image. Two chart values
   therefore agree when their actual ambient images agree. The
   point-dependent scalar action is retained throughout; no global
   dimension-function object is introduced by these value theorems.

   **Global dimension-function checkpoint (A11ak / SP52):**
   `FieldDimensionFunction.lean` constructs the actual structural
   residue-degree function on every locally finite-type \(k\)-scheme.
   An affine neighbourhood of the specialized point contains the
   generizing point. Specialization reflection through the actual open
   embedding transfers strict order and the cover relation into that
   chart. SP51's value comparison and the existing affine laws
   prove global strictness and the immediate-specialization unit step.
   The function is nonnegative, equals the existing affine construction
   as a whole object, and has compatible values under arbitrary open
   immersions over the field. No affine, quasi-compact or integral
   ambient premise or supplied gluing package is used.

   **Global height/carrier checkpoint (A11al / SP53):**
   `FieldSupportDimension.lean` identifies the constructed function with
   actual point height and reduced point-closure dimension. Nonnegative
   strictness supplies the upper bound; one actual affine chart, finite
   affine height and the proved normalization supply the lower bound.
   Each point height and each integral closed carrier dimension is finite
   without a global bound, quasi-compactness or Noetherianity of \(X\).
   The existing support degree is its actual carrier dimension, and
   fundamental-cycle membership in natural degree \(n\) is equivalent
   to dimension \(n\) for nontrivial coefficients. Actual open immersions
   preserve point height in this locally finite-type field setting.

   **Integral codimension checkpoint (A11am / SP54):**
   `IntegralCodimension.lean` proves finite integral ambient dimension,
   point coheight and actual support codimension, and
   \(\operatorname{codim}_X W+\deg_{\delta_{X/k}}W=d\), where
   \(d=\delta_{X/k}(\eta_X)=\dim X\). It also proves the full
   extended equality \(\operatorname{codim}_X W+\dim W=\dim X\).
   Finite-coheight induction uses the existing unit-step law, not a
   supplied uniform-chain theorem. The degree-\(d-n\) submodule is
   exactly finite cycles with nonzero coefficients on actual
   codimension-\(n\) carriers. Subtraction is in the integers, without
   an assumed \(n\leq d\); the fundamental-cycle converse retains
   nontrivial coefficients. No new carrier or cycle module is introduced.

   **Principal-relation codimension checkpoint (A11an / SP55):**
   `PrincipalRelationCodimension.lean` identifies the existing relation
   data in degree \(d-(n+1)\) with the same codimension-\(n\) carriers
   and units in their actual function fields. The carrier, function and
   ambient divisor are preserved by definitional equality. These are
   relations on codimension-\(n+1\) cycles. The data equivalence has no
   Noetherian premise; the existing relation map retains it.
   In `PrincipalRelations.lean`, generic-degree relation data are empty
   for any integral scheme with any supplied dimension function, without
   requiring a field or finite type. The existing Noetherian relation
   span is zero in that degree and rational equivalence is equality.

   **Rational coefficient checkpoint (A11ao / SP56):**
   `CoefficientExtension.lean` constructs coefficientwise cast on the
   existing homogeneous cycles and identifies their rational module with
   the scalar extension of the integral module. The equivalence sends
   \(q\otimes c\) to \(q c_{\mathbb Q}\), without an integrality,
   Noetherian or finite-type premise. `RationalChow.lean` defines the
   rational span of the same actual principal generators and proves
   \[
    \mathbb Q\otimes_{\mathbb Z}\operatorname{CH}_m^\delta(X)
    \simeq\operatorname{CH}_m^\delta(X;\mathbb Q),\qquad
    q\otimes[c]\longmapsto[q c_{\mathbb Q}].
   \]
   The rational class map is surjective and has precisely that relation
   kernel. The integral-to-rational Chow map preserves representatives;
   generic-degree relations still vanish. The quotient retains the
   existing Noetherian premise. The generic scalar-extension quotient
   proof uses universal properties, not flatness or an injectivity
   assumption; Chow rationalization may kill torsion.

   **Rational operation checkpoint (A11ap / SP57):**
   The graded closed pushforward now has one semiring-parametric core;
   its original integer names are definitional specializations.
   `CoefficientPushforward.lean` proves coefficient-cast compatibility
   on actual ungraded and homogeneous cycles, and degree preservation
   for the actual isomorphism open restriction, without Noetherianity.
   `RationalChowPushforward.lean` reuses the proved integral
   principal-generator image theorem to preserve the rational relation
   span and descend to rational Chow. Its actual representative,
   identity/composition, integral-rationalization and tensor-comparison
   formulas retain the original degree-compatibility and Noetherian
   premises. The canonical restricted dimension function supplies the
   degree compatibility. `RationalChowIsomorphism.lean` identifies the
   scalar extension of the existing integral Chow isomorphism with that
   geometric rational pushforward, and identifies its inverse on actual
   rational cycle representatives with the existing open restriction.
   Neither a second graded-isomorphism construction nor cancellation of
   Chow rationalization is used.

   **Integral-open local comparison checkpoint (A11aq / SP58):**
   `FunctionFieldTransport.lean` now constructs the contravariant
   function-field equivalence for an actual open immersion of integral
   schemes, together with its actual stalk-specialization and local
   algebra-map compatibility. No Noetherian or compactness premise is
   needed, and the previous isomorphism APIs specialize this same map.
   `SchemeLocalOrder.lean` proves local stalk-dimension invariance and
   embeds divisor points for open immersions of arbitrary schemes. The
   image is exactly the target divisor points in the actual open image,
   not all target divisor points. On integral schemes, target local
   Noetherianity suffices for the actual signed-order comparison; source
   local Noetherianity is derived. The existing isomorphism order theorem
   is a specialization and the existing point-equivalence forward map
   agrees with the new embedding.

   **Open-support and principal-divisor checkpoint (A11ar / SP59):**
   `OpenSupport.lean` proves that reduced ambient closure and nonempty
   actual ideal-comap restriction are inverse on integral supports.
   The nonempty criterion uses the actual ambient generic point, and
   chain codimension is preserved. For any semiring, the existing
   restriction reads the coefficient of the corresponding reduced
   ambient closure. None of these support/cycle statements requires
   ambient integrality, Noetherianity or compactness; empty restricted
   generators remain zero. `PrincipalDivisorTransport.lean` now proves
   restriction of principal divisors for integral open immersions.
   Target local Noetherianity and quasi-compactness supply the source
   hypotheses through the actual open map, so finite-cycle assembly is
   justified on both sides. The old isomorphism restriction theorem is
   a specialization. Neither a new cycle module nor a closed-image
   operation on the open immersion is used.

   **Grading and closed-carrier square checkpoint (A11as / SP60):**
   `OpenGrading.lean` constructs literal dimension-function restriction
   along an open immersion, proving strictness and the immediate-step
   condition from the actual specialization order. Both support degree
   comparisons are proved, and existing open restriction preserves the
   existing homogeneous cycle modules over every semiring. Its graded
   linear map retains actual representatives and identity/composition.
   The old isomorphism homogeneity theorem specializes it; open and
   closed restrictions of the dimension function agree when both apply.
   `OpenClosedBaseChange.lean` proves the raw finite-cycle square for
   an actual integral closed carrier and its possibly empty ideal-comap
   inverse image. Its proof compares actual generators, not an assumed
   base-change operation. These constructions need no ambient integral,
   Noetherian or compactness hypothesis.

   **Ambient generators and relation preservation (A11at / SP61):**
   `PrincipalDivisorRestriction.lean` proves the nonempty ambient
   principal-divisor restriction formula with the actual support
   function-field pullback, and the zero formula for an empty restricted
   carrier. Only local Noetherianity and quasi-compactness of the carrier
   are assumed; ambient finiteness and integrality are unnecessary.
   `PrincipalRelationRestriction.lean` restricts nonempty relation data
   with the same actual carrier, pulled-back unit and degree `n + 1`.
   This data construction needs no Noetherian premise. With Noetherian
   target, source Noetherianity is derived; the genuine graded relation
   generator restricts to its nonempty counterpart or to zero. The
   resulting span inclusion and preservation of the existing rational-
   equivalence predicate are proved, not supplied as inputs.

   **Open Chow maps and coefficient compatibility (A11au / SP62):**
   `ChowOpenRestriction.lean` descends the existing actual graded map
   through SP61's proved relation inclusion. It retains actual cycle
   representatives, identity and contravariant composition, with
   source Noetherianity derived from the target. `CoefficientRestriction.lean`
   proves that integer-to-rational coefficient extension commutes with
   the same raw and graded maps, without finiteness hypotheses.
   `RationalChowOpenRestriction.lean` proves rational-span preservation
   from the actual generator branches and descends the rational map.
   Its representative, identity/composition, integral-to-rational and
   full tensor-comparison formulas are proved. No injectivity of
   `chowRationalize` is used, and the quotient maps retain target
   Noetherianity as an explicit hypothesis.

   **Open restriction surjectivity (A11av / SP63):**
   `OpenRestrictionSurjectivity.lean` lifts finite cycles through reduced
   ambient support closures. The actual ideal-comap identity proves a
   cycle-level right inverse; the support-degree identity makes the lift
   homogeneous. Raw and graded restriction are thus surjective over every
   semiring without finiteness hypotheses. The integral and rational Chow
   maps are surjective by choosing and lifting actual homogeneous cycle
   representatives, with only target Noetherianity assumed. The private
   closure lift is not a Chow map: preservation of rational equivalence
   by that lift is not supplied or used.

   **Completed at SP110:** the actual reduced-complement support comparison
   proves kernel=image on finite and homogeneous cycles. Lifting open
   principal relations through closure and the function-field equivalence
   proves localization exactness on the integral and rational Chow quotients.
   The target's actual
   rational Chow groups and their intersection/Betti structure still
   require a geometric identification.
   A pure-dimensional or componentwise extension is needed
   for reducible targets; smoothness alone does not make all connected
   components have the same dimension. The current integral quotient's
   Noetherian premise is retained; the general scalar-extension comparison
   is now proved independently of the earlier split-case adapter.
   General proper pushforward still needs its norm
   compatibility; general flat/Gysin operations need
   their own principal-relation comparisons and quotient descent.
   Absolute
   relations may use larger-dimensional supports outside the relative
   product, so no injectivity on Chow follows from the closed inclusion.
   Establish flat/Gysin comparison and properness
   on the selected domain before promoting `graphCycleLinearMap` to a
   Chow algebra map. No claim that \(r\) is étale follows from étale \(p\).
   The supportwise outer pushforward is proved; an ambient projection map
   on all cycles is not supplied merely by separatedness.

3. **For the optional projector route, connect the auxiliary geometry to
   the prescribed Hodge target.** Fix
   \((X,p,\alpha)\) independently of the cover. Graph correspondences on
   \(\bar Y\) do not automatically act on
   \(\mathbb Q(-p)\oplus H^{2p}(X,\mathbb Q)\). Name the actual geometric
   correspondence or morphism connecting them, with its degree, variance,
   properness, and multiplication compatibilities. Construct the genuine
   target Chow/Betti model and its detection map, then the residual map and
   chosen projector in that target. **Acceptance:** prove
   \(\theta(a_H)=\alpha\) and
   \(\rho(\Pi)\Theta=\Theta P_{a_H}\) from the geometric construction.
   For the full chosen-projector conclusion, prove residual surjectivity
   for the current cancellation argument, or prove the full action equality
   directly. No recipe may begin by choosing a cycle representing
   \(\alpha\). Writing a non-circular candidate for this step is an early
   design gate, not something postponed until the graph infrastructure is
   finished.

4. **Establish coverage and discharge the remaining inputs.** Show that
   the construction works for every prescribed class in the claimed
   geometric family; identify which hypotheses are proved and which remain
   source inputs. The universal Hodge conclusion requires all genuine
   \(X,p\), not just a supplied abstract indexing family. Keep the
   additional Galois replacement theorem separate if the stronger reverse
   coverage equivalence is also sought. **Acceptance:** instantiate the
   existing endpoint using constructed data, with no hypothesis that is
   merely the desired class-generation or realization conclusion renamed.

After B4i's finite-normalization construction, B4j constructs the finite
etale tensor source and actual evaluations, proves generic surjectivity
from normal-closure generation, and identifies the corresponding generic
kernel quotient with `N`. B4k constructs the canonical localization/base-
change comparison `K⊗_B P_B ≃ P_K` and proves equality of evaluator
homomorphism composites. B4l constructs the selected generic factor and
its canonical idempotent under separability. B4m proves the actual
integral section and selector, the evaluation-preserving quotient
comparison with `IntCl_B(N)`, and its whole-ring finite-etale conclusion.
The focused suite verifies the actual scheme-chart ring specialization
without Noetherianity. B4n implements the named actual affine normalized
cover, its finite-etale structural maps and marked refinement, with exact
factorization on the chart and over `X`; the checkpoint is validated.
B4o proves same-ambient localization, principal-open restriction and
both actual structural/refinement squares on nested affine charts.
Its generic identity/composition laws are proved. Next assemble actual
overlap/coherence and cocycle data, gluing and the compatible global
Galois action. The trace-section route bypasses
whole-source integral-closedness and needs no Noetherian-base premise.
The earlier affine-cover interfaces retain their explicit base normality,
Noetherianity and upstairs-normal-stalk inputs; the global Galois
refinement remains subsequent. Finiteness and full-visible separation
are already proved without a separately supplied second affine algebra.
The existing
fixed-field, selector and trace consumers now use extension separability;
core-freeness and its full-visible/inertia/extension consumers need none.
Deriving normal stalks from smooth geometry, the global finite etale
Galois refinement and gluing remain separate.
Finiteness and etaleness of the actual
inverse-image section algebra now follow from the scheme morphism; the
normalization identification uses the existing upstairs function field
and commutes over the original base. A genuinely nonempty-boundary route remains an
alternative requiring its own quotient regularity or all-section landing.
The projective-bundle recipe, its PB0 chart, and the
elliptic curve/chart/point construction are optional deferred examples;
their detailed analyses are preserved above.
SP110 completes L1--L3 for the localization stream; this remains auxiliary
to the selected geometric route. Actual integral/rational Chow
quotients and their open/closed exact sequences are constructed; the general
graph-to-Chow algebra, target action and class coverage remain the distinct
obligations recorded above.
