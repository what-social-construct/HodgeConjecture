# Projection degrees on the Chow group of the quadric square

Working note, 2026-12-28. Projection degrees at [e02b875](https://github.com/what-social-construct/HodgeConjecture/commit/e02b875dd4c008bfe174f9e830fcf15f29b1d255). Follow-up to
[the graph flips](0086-graph-flips.md), committed and pushed at
[0e1142f](https://github.com/what-social-construct/HodgeConjecture/commit/0e1142f8afe843ef45cd169d4316eef94b73dd25).
All declarations below are under `HodgeConjecture`.

## Result

Let $k$ be any field and $X=\mathbb P^1_k\times_k\mathbb P^1_k$.
For either projection $\pi_i:X\times_k X\to X$, set

$$
 D_i[W]=
 \begin{cases}
 [k(W):k(X)]& W\to X\text{ dominant},\\
 0&\text{otherwise}
 \end{cases}
$$

on integral surfaces. Both $D_i$ annihilate the degree-two principal
relations, so they give rational linear forms on
$\mathrm{CH}_2(X\times_k X)_{\mathbb Q}$. The Lean weights are
residue field finranks at generic points. The precise statements are
`QuadricGenericFiber.killsPrincipal_fst` and `killsPrincipal_snd` in
[QuadricGenericFiber](../../HodgeConjecture/Correspondence/QuadricGenericFiber.lean).
They use `graphPairDimensionFunction` and `graphChowDimension`, with the latter
proved equal to two by `product_degree`. Descent uses the existing
`GraphProjectionDegree.descends_iff`. No smoothness assumption on the
relation carrier or its fiber is used.

## The generic-fiber comparison

Let $f:T\to X$ be dominant, quasi-compact and locally of finite type,
with $T,X$ integral and $T$ Noetherian. Write $\eta=\eta_X$,
$K=\kappa(\eta)$, $F=T\times_X\operatorname{Spec}K$,
$j:F\to T$ and $q:F\to\operatorname{Spec}K$. The following facts
explain exactly which terms survive.

1. [GenericFiberStalk](../../HodgeConjecture/Cycles/GenericFiberStalk.lean)
   proves `SchemeCycles.genericFiber_stalkMap_isIso` at every point
   of $F$. Only integrality of $X$ is required. The projection $j$ is
   flat and a preimmersion. [GenericFiberGeometry](../../HodgeConjecture/Cycles/GenericFiberGeometry.lean)
   proves integrality of $F$ and `genericFiberι_functionFieldMap_isIso`.
   The fiber of a proper map is proper over the residue field.
2. In [GenericFiberDegree](../../HodgeConjecture/Correspondence/GenericFiberDegree.lean),
   `GenericFiberDegree.mem_range_spread` identifies fiber supports
   with precisely the horizontal supports in $T$, by reduced closure.
   `value_spread` and `degree_restrict` preserve the individual
   weights and the weighted sum. Vertical supports have zero weight.
3. [StalkIsoDivisor](../../HodgeConjecture/Cycles/StalkIsoDivisor.lean)
   proves `SchemeCycles.principalDivisor_apply_of_stalkIso` for a
   dominant map of integral Noetherian schemes inducing stalk
   isomorphisms everywhere. This also compares the zero coefficients
   outside codimension one.
4. In [GenericFiberPrincipal](../../HodgeConjecture/Correspondence/GenericFiberPrincipal.lean),
   `GenericFiberDegree.restrict_principal` and `degree_principal_fiber`
   give, for every $u\in \kappa(\eta_T)^\times$,

$$
 \operatorname{res}_\eta(\operatorname{div}_T u)
   =\operatorname{div}_F(j^*u),\qquad
 D_f(\operatorname{div}_T u)=D_q(\operatorname{div}_F(j^*u)).
$$

`principal_iff_fiber` gives equivalence of the two universal
degree-zero statements since $j^*$ is an isomorphism on function
fields. For a quasi-compact locally finite type map $\pi:Y\to X$
with $Y$ Noetherian and $X$ integral, `killsPrincipal_iff_fiber`
applies this to every dominant integral relation carrier of degree
$n+1$, for any dimension function on $Y$ and integer $n$.
It uses the non-dominant case already settled in
`GraphProjectionDegree.killsPrincipal_iff_dominant`.

## Why the quadric fibers have degree zero

For a horizontal carrier $T\subset X\times_k X$ of degree three,
`QuadricGenericFiber.carrier_dimension` and `fiber_dimension` give
$\dim T=3$ and $\dim F=1$. They use
`SchemeCycles.genericFiber_dimension` in
[GenericFiberDimension](../../HodgeConjecture/Cycles/GenericFiberDimension.lean).
For a dominant locally finite type map between integral schemes
locally of finite type over a field this proves
$\dim X+\dim F=\dim T$ by additivity of transcendence degree.
The pointwise version `fiber_point_height_add` works over arbitrary
base points and uses Mathlib's specialization order.

[ProjectiveLineBaseChange](../../HodgeConjecture/Geometry/ProjectiveLineBaseChange.lean)
proves `ProjectiveLineBaseChange.square` for every homomorphism of
commutative rings by gluing the two chart pullbacks.
[ProductFiber](../../HodgeConjecture/Geometry/ProductFiber.lean)
proves `ProductFiber.square` and `closed_fiber` by pullback pasting.
Thus `QuadricGenericFiber.fiber_embedding` gives a closed immersion
$F\hookrightarrow \mathbb P^1_K\times_K\mathbb P^1_K$ over $K$.

For any integral curve closed in this product, one of the projections
$g:F\to\mathbb P^1_K$ is dominant. Otherwise both coordinates of its
generic point are closed, so the point in the product is closed,
contradicting dimension one. This is
`SchemeCycles.dominant_projectiveLineProduct_projection` in
[ProductCurveProjection](../../HodgeConjecture/Cycles/ProductCurveProjection.lean).
The projection is proper. In
[ProperCurveFinite](../../HodgeConjecture/Cycles/ProperCurveFinite.lean),
`isFinite_of_dominant_proper_curve` proves finiteness of a dominant
proper map of integral curves with Noetherian source, using finite
fibers and the proper quasi-finite criterion.

Let $p:\mathbb P^1_K\to\operatorname{Spec}K$ be the structure map.
[FiniteProjectionDegree](../../HodgeConjecture/Correspondence/FiniteProjectionDegree.lean)
proves `GenericFiberDegree.degree_finitePushforward` and
`principal_of_finite` by the residue degree tower law and the existing
`SchemeCycles.finitePushforward_principalDivisor`. Hence

$$
 D_q(\operatorname{div}_F v)
 = D_p(g_*\operatorname{div}_F v)
 = D_p(\operatorname{div}_{\mathbb P^1_K} N_g v)
 = 0 .
$$

The final equality holds over **any** field. At a finite point
defined by a monic irreducible $P$, the weight is $\deg P$, and at
infinity it is one. These are
`ProjectiveLineCycles.residueFieldDegree_finiteDivisorPoint` and
`residueFieldDegree_infinityDivisorPoint` in
[ProjectiveLineResidueWeights](../../HodgeConjecture/Cycles/ProjectiveLineResidueWeights.lean).
[ProjectiveLineWeightedDegree](../../HodgeConjecture/Correspondence/ProjectiveLineWeightedDegree.lean)
proves `GenericFiberDegree.degree_principal_eq_finsum` and
`projectiveLine_principal_degree` using the existing weighted
`SchemeCycles.ProjectiveLineDegree.principalDegree_eq_zero`.
This avoids imposing algebraic closure on $\kappa(\eta_X)$.

`QuadricGenericFiber.principal_curve` assembles the argument for
integral curves in the split quadric. The second projection on the
square follows by transposition using
`GraphProjectionDegree.killsPrincipal_snd`.

## The split summand over $\mathbb C$

[QuadricGraphDescent](../../HodgeConjecture/Realization/QuadricGraphDescent.lean)
works with the existing quadric retraction $r(x,y)=(x,0)$. Set
$C=\mathrm{CH}_2(X\times X)_{\mathbb Q}$ and $D=(D_1,D_2)$.

* `QuadricGraphDescent.separated` proves injectivity of
  $(a,b)\mapsto a[\Delta]+b[\Gamma_r]$.
* `degrees_class` and `degrees_section` give $D\circ s=1$ for
  $s(a,b)=b[\Delta]+(a-b)[\Gamma_r]$. The linear equivalence
  `decompose` sends $z$ to $(Dz,z-s(Dz))$, with inverse
  $(v,w)\mapsto w+s(v)$. Thus $C\simeq\mathbb Q^2\oplus\ker D$.
* `byClass_class` gives the descent of the specific degree-based
  extension to all of $C$. On $s(a,b)$ it gives the compatible cycle,
  divisor Chow and Betti operators `weights a b`. In particular
  `byClass_reflection` gives $1-2r^*$ on the class
  $[\Delta]-2[\Gamma_r]$. The existing three-label comparison now
  intertwines each endpoint flip on these Chow classes by `class_flip`.

There is a useful limitation. `degrees_automorphism` gives $(1,1)$ on
every automorphism graph. In particular `exchange_difference_mem_ker`
puts $[\Gamma_{\rm swap}]-[\Delta]$ in $\ker D$ and `byClass_exchange`
gives the identity. The geometric exchange interchanges the ruling
classes. These degrees therefore cannot recover the usual action of
every correspondence. The proof makes no assertion that $\ker D$
vanishes or that it equals a Hodge obstruction space. A general
geometric action and the comparison with the Hodge target remain
separate dependencies.

## Verification

From the repository root run
`LEAN_NUM_THREADS=1 make LAKE='lake --no-cache' check-toric-fixed`.
Lean 4.35.0 passed all 263 import checks, the 5,359-job build and
38 examples. [The declaration audit](../ToricFixedVerification.lean)
checked 534 declarations including the 94 new public names in the
15 modules above. The permitted axioms are `propext`,
`Classical.choice` and `Quot.sound`.
