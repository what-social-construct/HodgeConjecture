# Constructing supported ambient Betti realizations (2026-12-22)

The main construction is at `7ccbc481661acaab69dd83dda8eea87d2eec4058`.
Chart independence and the closed-support criterion are at
`e4e8ed85894d02760fbae066c7b7f8e7850d980e`. The preceding local checkpoint is
`19cb72fcb3b0e332f3a420fec67ae7a7c20fe695`.
Theorem 1.12, Proposition 1.13 and Corollary 1.14 in the [manuscript](../../paper/main.tex)
continue the [open restriction theorem](0071-open-cycle-class.md).
The [declaration inventory](../AmbientCycleClassVerification.lean)
lists every new public name. The [parity table](0005-semantic-parity-cleanup.md#construction-of-supported-ambient-realizations)
groups them by mathematical use.

## Exact construction

Use the root namespace `HodgeConjecture` and the following inputs.

```lean
open AlgebraicGeometry CategoryTheory HodgeConjecture
open SchemeCycles OpenCycleClass AmbientCycleClass
variable {Y : Scheme.{0}} [IsNoetherian Y]
  (p : Y ⟶ Spec (.of ℂ)) (δ : DimensionFunction Y) (n : ℤ) (k : ℕ)
  (τ : Representatives p δ n (k + 1))
```

Write $T=Y(\mathbf C)$, $m=k+1$, and
$H^m_F(T)=H^m(T,T\setminus F;\mathbf Q)$. For every integral closed
subscheme $Z$ of support degree $n$, the input $\tau_Z$ is in
$H^m_{Z(\mathbf C)}(T)$. The manuscript uses $k$ for the Chow index
and $m$ for the Betti degree. In Lean the Chow index is $n$.

1. [AmbientCycleClass](../../HodgeConjecture/Realization/AmbientCycleClass.lean)
   constructs the linear combination on the existing homogeneous cycles.
   For any $m\ge 0$ and any assignment $Z\mapsto a_Z\in H_B^m(Y,\mathbf Q)$,
   `killsPrincipal_iff` proves existence and uniqueness of a rational linear map
   on $\mathrm{CH}_n^\delta(Y;\mathbf Q)$ taking $[Z]$ to $a_Z$ exactly
   when the combination kills each actual rationalized principal relation.
   The index is an integral closed carrier of degree $n+1$ and a unit of
   its function field. The proof uses the existing rational span and quotient.
2. [CycleResidues](../../HodgeConjecture/Realization/CycleResidues.lean)
   takes $a_Z=\operatorname{forg}(\tau_Z)$. For
   $c=\sum_i a_i Z_i$ use only distinct supports with nonzero coefficients,
   put $F_i=Z_i(\mathbf C)$, $F=\bigcup_i F_i$, and form
   $t(c)=\sum_i a_i e_{F_i,F}\tau_{Z_i}$ by genuine relative extensions.
   No disjointness is assumed. The sum for zero has empty support.
   In positive degree `hasResidues_iff` gives the exact criterion
   $$
   \begin{aligned}
    &\forall c\text{ an ambient principal divisor}, \quad \exists b_c\in H^{m-1}(T\setminus F;\mathbf Q),\quad
    \partial_F b_c=t(c)\\
    &\quad\Longleftrightarrow\quad
    \exists! L:\mathrm{CH}_n^\delta(Y;\mathbf Q)\to_{\mathbf Q}H_B^m(Y,\mathbf Q), \quad \forall Z,\ L[Z]=\operatorname{forg}(\tau_Z).
   \end{aligned}
   $$
   The boundary comes from the [original pair sequence](../../HodgeConjecture/Realization/Betti/Residue.lean).
   A principal divisor can give a nonzero supported class. Exactness requires
   only its image under forgetting to vanish.
3. For `h : HasResidues p δ n k τ`, the map is `ofResidues p δ n k τ h`.
   `ofResidues_apply` computes $L[c]=\operatorname{forg}(t(c))$ on any
   representative. `ofResidues_respectsSupports` proves the hypothesis of
   Theorem 1.11. The compatible open maps are unique and their values on
   integral generators are pullbacks of the absolute orientations on the
   reduced closures. `supported_iff_ofResidues` proves that this construction
   exhausts the supported maps. Uniqueness is for fixed generator values.
   Nothing forces uniqueness of the individual lifts in general.

## Geometric reductions

- [SupportRemoval](../../HodgeConjecture/Realization/Betti/SupportRemoval.lean)
  proves short exactness for the triple $T\supseteq T\setminus C\supseteq
  T\setminus F$ when $C\subseteq F$. The kernel of supported restriction
  is the image of $H^m_C$. Its vanishing gives injectivity. Vanishing of
  $H^{m+1}_C$ gives surjectivity. Together they give a unique extension of
  an orientation on the remaining stratum. These statements use the actual
  pullback to the complement with its subtype topology.
- [PuncturedNeighborhood](../../HodgeConjecture/Realization/Betti/PuncturedNeighborhood.lean)
  constructs a class by the boundary on $U\setminus F$ and inverse excision
  for $F$ closed and $U$ an open neighborhood. Its absolute image consists
  precisely of the classes vanishing on $U$ and $T\setminus F$. One
  neighborhood covering the support is an input to this construction.
- [CycleIntersections](../../HodgeConjecture/Realization/CycleIntersections.lean)
  proves that intersections of distinct equal-degree supports have strictly
  smaller degree. [LocalCycleClass](../../HodgeConjecture/Realization/LocalCycleClass.lean)
  uses `LowerVanishing p δ n m`, namely $H^m_{D(\mathbf C)}(T)=0$ for
  every closed $D\subseteq Y$ with $\delta(y)<n$ throughout. Under this
  hypothesis, `hasComponentResidues_iff` reduces the criterion to
  $R_i\partial_F b_c=a_iR_i e_{F_i,F}\tau_{Z_i}$ on every component.
  Here $R_i$ removes the crossings and then all the other pieces. One common
  $b_c$ must work for all $i$. Joint detection and vanishing of the other
  summands are proved. The assumption is automatic when $n\le\delta(y)$
  everywhere, in particular for structural zero-cycles. Extending across
  lower-dimensional exceptional loci with `extend` or `fromPunctured`
  also uses `LowerVanishing p δ n (m+1)`.
- In Betti degree two, [WindingResidues](../../HodgeConjecture/Realization/WindingResidues.lean)
  derives the component equations from `HasLocalEquations`. For each
  principal cycle choose one continuous nonvanishing complex function on
  its complement. On each separated piece choose an open neighborhood of
  the whole surviving support and a nonvanishing parameter $t_i$ on its
  punctured part. Require $f=u_i t_i^{a_i}$ there with $u_i$ continuous
  and nonvanishing on the neighborhood, and identify the parameter's
  winding boundary with the restriction of the chosen orientation. The
  exponent is the actual signed integer coefficient of the ambient divisor.
  [WindingProduct](../../HodgeConjecture/Realization/Betti/WindingProduct.lean)
  proves additivity and the signed power law by detection on the two coordinate
  circles of the torus. The extending unit contributes zero to the relative
  boundary. With lower-support vanishing, `ofLocalEquations` gives a
  supported map on the quotient. It requires no absolute divisor identity.
- [PuncturedIndependence](../../HodgeConjecture/Realization/Betti/PuncturedIndependence.lean)
  proves naturality under pullback of pairs and shrinking. For two open
  neighborhoods of the same closed support and parameters $t,s$ differing
  by $s=ut^a$ on the punctured overlap with a continuous unit $u$ on
  the entire overlap, the relative winding classes satisfy $\tau_s=a\tau_t$.
  For $a=1$ this proves independence under a change of equation by a unit.

## Fixed closed support and the Hodge program

[SupportedSpan](../../HodgeConjecture/Realization/SupportedSpan.lean)
specializes the SP111 question to the map constructed by `ofResidues`.
Let $i:D\hookrightarrow Y$ be closed and $F$ the complex points over its
image. Let $S_D$ be the rational span in $H_F^m(T)$ of the extensions
of $\tau_{i(W)}$ for all degree-$n$ integral $W$ on $D$ with the induced
grading. For each $\gamma\in H_F^m(T)$, `representable_iff_span` gives

$$
\exists c\in Z_n(D;\mathbf Q),\ L[i_*c]=\operatorname{forg}(\gamma)
\quad\Longleftrightarrow\quad \gamma\in S_D+\operatorname{im}\partial_F.
$$

Indeed, the formula on closed cycles identifies their realized image
with $\operatorname{forg}(S_D)$. For an open immersion $j$ whose image
is complementary to $i$, `exists_closed_lift_iff` proves actual Betti
localization. Then `vanishing_criterion_iff_span` shows that all classes
vanishing under $j^*$ come from cycles on $D$ exactly when this sum
is the full relative group. The basis hypothesis in the general
[SP111 consumer](../../HodgeConjecture/Realization/Chow/SupportedClass.lean)
can thus be weakened for this map. Existence of $D$ and membership of
a chosen lift are separate geometric questions.

## Cases where the input has been constructed

- [TopDimensionalCycleClass](../../HodgeConjecture/Realization/TopDimensionalCycleClass.lean)
  gives the normalized map to $H^0$ when $\delta\le n$ exactly if each
  degree-$n$ complex support is a union of path components. Openness of
  those algebraic supports suffices. For irreducible $Y$ and $n=\delta(\eta_Y)$
  this is automatic. The reduced ambient generator goes to the constant one.
  The map is supported, injective if $T$ is nonempty and bijective if $T$
  is path-connected. Reducedness and smoothness are unnecessary.
- [ProjectiveLineSupported](../../HodgeConjecture/Realization/DeRham/ProjectiveLineSupported.lean)
  identifies the complex support of every structural degree-zero generator on a
  locally finite type complex scheme with a singleton. On $\mathbf P^1$
  the original oriented point Thom class gives the unique lift of the original
  generator at that support. [ProjectiveLineResidues](../../HodgeConjecture/Realization/DeRham/ProjectiveLineResidues.lean)
  gives a second construction. On raw rational zero-cycles the boundary
  criterion is equivalent to coefficient degree zero. The proved algebraic
  principal degree theorem supplies it. Only after descent is the resulting
  map compared with the original canonical cycle class.
- [ClopenSupported](../../HodgeConjecture/Realization/ClopenSupported.lean)
  proves that gluing on complementary open immersions preserves and reflects
  support on both summands, including unequal and empty summands.
  The original split projective-line map thus restricts to every open
  in Chow degree zero and Betti degree two.

## Remaining dependency for Hodge

For a smooth projective complex variety of dimension $d$ and codimension
$r>0$, take the structural grading, $n=d-r$ and $m=2r$. The unrestricted
descent theorem needs normalized geometric orientations on integral
supports and the principal residue comparison. Support and descent alone
also allow zero orientations and do not imply the intended normalization.
The component method uses lower-support vanishing in degree $2r$ and
extension from the smooth stratum also uses degree $2r+1$.

The next geometric step for divisors is to pass from a rational function
on the scheme to a continuous nonvanishing function on the complement
with the prescribed local unit-times-power presentation. One must match
the exponent to the existing algebraic order and construct orientations
on the smooth stratum. The overlap theorem compares two neighborhoods
each containing the full chosen support. Descent from an atlas covering
different portions of that support remains to be proved.
Higher codimension requires its own orientation and residue construction.
No general purity, Hodge-type or prescribed-class surjectivity conclusion
follows. The collision and discrete finite étale specializations stay with
Galois. The checked toolchain is Lean `v4.35.0` with Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. No version pin changed.
The general constructions in `WindingResidues` and `SupportedSpan` import
no collision, HodgeH or project input modules. The P¹ examples retain
the existing transitive dependency on `Inputs.FixedInertia`.

## Local checks

- `LEAN_NUM_THREADS=1 make check-ambient-cycle-class` checked the 201
  import rules, built the focused targets and ran the signed reciprocal,
  structural bottom-degree and arbitrary-open tests. All 150 distinct
  public declarations passed the enforced `Lean.collectAxioms` allowlist
  of `propext`, `Classical.choice` and `Quot.sound`.
- `LEAN_NUM_THREADS=1 make check-clopen-chow` passed the existing 81
  axiom checks, including the swapped-output control.
- `LEAN_NUM_THREADS=1 make check-integration` completed the 5,496-job
  build and the root inventory, including all 30 new public checks.
  The two existing placeholders in `Challenge.lean` still warn.
  Neither is an axiom dependency of the audited results.
- `latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex` rebuilt
  the 132-page manuscript. The construction is on page 11, top degree
  and closed supports on page 12, the split-cover consequence on page 13,
  and the Lean crosswalk on pages 97–98. The log has no unresolved
  references or overfull boxes. PDF SHA-256 is
  `0fbba2df45882b275aa687873d3810e77dde33d5e348f34755fe99a895c0c38c`.
