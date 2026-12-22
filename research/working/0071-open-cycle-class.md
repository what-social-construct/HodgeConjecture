# Naturality on open subschemes and complementary clopens (2026-12-22)

The proof modules and focused verification are committed locally at
`b89183548d09556424fa1a419c261f7e9576c0bf`.

## Result and inputs

[Theorem 1.11 and the following paragraph](../../paper/main.tex)
give criteria for an **independently supplied ambient map**. The
[previous comparison](0070-clopen-chow.md) starts with two component
maps. This result runs in the other direction and also covers opens
that have no open complement.

The public namespace is `HodgeConjecture.OpenCycleClass`. In
[`Realization/OpenCycleClass.lean`](../../HodgeConjecture/Realization/OpenCycleClass.lean)
the context is

```lean
open AlgebraicGeometry CategoryTheory HodgeConjecture
open HodgeConjecture.SchemeCycles HodgeConjecture.OpenCycleClass

variable {U Y : Scheme.{0}} [IsNoetherian Y]
  (p : Y ⟶ Spec (.of ℂ)) (δ : DimensionFunction Y)
  (n : ℤ) (m : ℕ)
  (L : RationalChowGroup δ n →ₗ[ℚ] SchemeBetti.Cohomology p m)
  (i : U ⟶ Y) [IsOpenImmersion i]
```

Write $r_i$ for `rationalChowOpenRestriction δ i n` and $b_i$ for
`SchemeBetti.pullback (y := p) i rfl m`. For $Z$ an integral closed
subscheme of degree $n$, $[Z]$ is the ordinary rational fundamental
class. Its support $F_Z$ consists of the scheme-valued complex points
whose underlying point lies in $|Z|$. Denote by $H^m_F$ the relative
singular group of the pair $(Y(\mathbf C),Y(\mathbf C)\setminus F)$
with rational coefficients. All these groups use the native cochains.

`respectsSupports_iff p δ n m L` proves the equivalence

- For every such $Z$ there exists $\tau_Z\in H^m_{F_Z}$ whose image
  under forgetting support is $L[Z]$.
- For every open immersion $i$ there is a unique rational linear map
  $L_U:\mathrm{CH}_n^{\delta\circ i}(U;\mathbf Q)\to H_B^m(U,\mathbf Q)$
  with $L_U r_i=b_i L$.

Each relative lift can be chosen independently. No purity theorem, linear
choice of lifts, structural grading, pure dimension, smoothness, or
nonemptiness is assumed. The same $m$ is used throughout. Lean derives
Noetherianity of $U$ from that of $Y$.

To prove sufficiency, pull a lift of a boundary generator back to the
empty support. It vanishes, and forgetting support commutes with
pullback. Integral generators span the rational quotient on the closed
complement. [Chow localization](../../HodgeConjecture/Cycles/ChowLocalization.lean)
now gives $\ker r_i\subseteq\ker(b_i L)$. The map `restrict` is the
induced map along the surjection $r_i$. For necessity apply naturality to
$Y\setminus Z$. The kernel of restriction there is the image of forgetting
support, by [`SingularSupports.exists_forget_iff_pullback_eq_zero`](../../HodgeConjecture/Realization/Betti/SupportedRestriction.lean).
This identifies the relative exact sequence with pullback along the
actual open embedding in every degree, including zero.

The induced map satisfies the same support condition. For a second open
$k:V\hookrightarrow U$ the twice restricted class of $r_{i\circ k}z$
is $b_{i\circ k}Lz$ after identifying the composite structure map.
If an independent rational linear $a$ on $U$ is given, the exact comparison remaining
under the support hypothesis is
$a[D]=b_i L[\overline D]$ for each integral degree-$n$ support $D$
in $U$. Here $\overline D$ is its reduced closure. Closure is used
only on individual generators.

## One complementary pair

[`ClopenBetti.natural_iff_complement_supported`](../../HodgeConjecture/Realization/ClopenNaturality.lean)
assumes complementary open immersions $i:U\to Y$, $j:V\to Y$ and their
closed-immersion instances, derived as in [0070](0070-clopen-chow.md).
Write $s_i,s_j$ for the closed Chow pushforwards. For a given rational linear $a$ on $U$,

$$
b_iL=a r_i\quad\Longleftrightarrow\quad
b_iLs_i=a \quad\text{and}\quad
Ls_j(y)\in\operatorname{im}(H^m_{j(V(\mathbf C))}\to H_B^m(Y,\mathbf Q))
\ \text{ for all }y.
$$

The support condition in this test concerns the whole opposite component.
Reverse the pair for the second test. If $L$ already respects each integral
support, both maps exist, $L_U=b_iLs_i$ and $L_V=b_jLs_j$. The native
`ClopenBetti.cycleClass` built from them equals $L$. Thus the earlier
extension-by-zero and projector formulas apply directly to $L$. Either
piece can be empty. A single clopen pair imposes no test on restrictions
to smaller opens within a component.

## Original split double cover

[`SplitDoubleCoverBetti.clopen_cohomologyEquiv`](../../HodgeConjecture/Realization/DeRham/ProjectiveLineClopenNaturality.lean)
identifies the cochain splitting with the pair of analytic pullbacks in
every degree on $X\sqcup X$ over any complex scheme $X$ in universe zero,
after transporting the two composite structure maps. For the existing
projective-line cover in Chow degree zero and Betti degree two,
`ProjectiveLineDoubleCoverCoverage.upstairsCycleClass_inl` and
`upstairsCycleClass_inr` give both restriction equations with the actual
open restrictions and the two original structural regradings.
`upstairsCycleClass_eq_clopen` identifies the map with native gluing.
`upstairsCycleClass_push` proves both extension-by-zero formulas.
These results do not assume a general cycle-class construction or the
support hypothesis for every integral generator.

[The focused verification](../ClopenChowVerification.lean) also swaps
the two Betti outputs. In `ClopenChowVerification.Swapped.no_left_restriction`
no rational linear map on the first component makes that square commute.
The infinity class pushed from the second component restricts to zero on
the first, but the swapped output restricts to the nonzero generator.

## Scope and provenance

The exact [parity table](0005-semantic-parity-cleanup.md#naturality-of-ambient-realizations)
lists the corresponding public names and their roles. The previous local
tip is `002f88abd64ed2c8e30ae7a2510ce134d287003b`. The checks use the existing Lean and Mathlib pins in [0070](0070-clopen-chow.md).
The general comparison uses neither the Galois package nor HodgeH. The
split-cover example retains the pre-existing transitive import of
`Inputs.FixedInertia` via finite pushforward. Collision and discrete finite
étale specializations stay with Galois.

For the general Hodge program the outstanding geometric task is to
construct the ambient realization and prove the supported representative
condition, or to check the weaker component tests for the chosen pair.
A cycle whose image is a prescribed Hodge class is a separate requirement.

## Local checks

- `LEAN_NUM_THREADS=1 make check-clopen-chow` passed the 183 layer checks,
  both focused builds, open and empty tests, and the split P¹ comparisons.
  All 81 distinct names passed `Lean.collectAxioms`, each with exactly
  `propext`, `Classical.choice` and `Quot.sound`. These include all 29 new
  public library declarations, both swapped-output controls and the previous
  50 declarations.
- `LEAN_NUM_THREADS=1 make check-integration` passed the 5,478-job build
  and `research/Verification.lean`. All 14 new public root checks resolved.
  The two existing statement placeholders in `Challenge.lean` still warn.
  Neither is used by any of the audited declarations.
- `latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex` rebuilt the
  129-page manuscript. Theorem 1.11 and the single-pair criterion are on
  page 10, the original split P¹ comparison is on page 11, and the main
  Lean crosswalk entries are on page 95. The log has no unresolved
  references or overfull boxes. The PDF SHA-256 is
  `a22c06817dac9fa32daa48cdffb54956e3716d84c12441508887343ed83ba500`.
