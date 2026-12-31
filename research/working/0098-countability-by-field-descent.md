# Countability from field extension and two lifts of one slice

Working note, 2026-12-30. This follows the [plane argument](0097-plane-injectivity.md)
at `8f905bf729337a3e8a557133d259c67141f48c46` and the
[manuscript](../../paper/main.pdf#page=72) at
`9769d4f1582acc2aaec095bc7f6570d972ac9f5a`.

## Result and status

Write $k=\overline{\mathbf Q}\subset\mathbf C$,
$W=\mathbf A^3_{\mathbf C}$, $T_F=\mathbf A^4_F$ and
$p:T_{\mathbf C}\to T_k$ for the field projection.
Fix a prime $\ell$, including $\ell=2$, and put
$H(Y)=H^i(Y_{\mathrm{ét}},\mu_{\ell^n})$ for $i>0$ and $n\ge0$.

**Lean checks an unconditional splitting**
$$
 H(W)\ \longrightarrow\ H(T_{\mathbf C})/p^*H(T_k)
 \ \longrightarrow\ H(W)
 \qquad\text{with composite }1.
$$
Consequently countability of this quotient suffices for countability on
three-space. Surjectivity of $p^*$ gives the stronger conclusion $H(W)=0$.

**On paper** the projection is the base change of the quasi-compact,
quasi-separated affine scheme $T_k$ along the extension of separably
closed fields $k\subset\mathbf C$. The sheaf $\mu_{\ell^n}$ pulls back to
$\mu_{\ell^n}$ and is killed by $\ell^n$, invertible in characteristic
zero. Apply [Stacks Project, Lemma 59.90.2(1), Tag 0F0B](https://stacks.math.columbia.edu/tag/0F0B)
to the sheaf in degree zero. Thus $p^*$ is an isomorphism. In particular
$H^2(W_{\mathrm{ét}},\mu_\ell)=0$, which proves the requested countability
without assuming a size bound or using singular cohomology.

**The next step** [identifies the pullback](0099-pullback-on-finite-tate-cohomology.md)
and reduces surjectivity of `EtaleRuling.fieldPull ℓ 2 1` to surjectivity
on one derived Hom group. The existing proof from
[Milne, Theorem 19.1(b)](https://www.jmilne.org/math/CourseNotes/LEC.pdf#page=123)
instead provides finiteness on $W$ directly. Both named theorems are
external to the Hodge build. Countability of $k$ enters only in finding
a moved parameter. Counting all covers over $\mathbf C$ would be unjustified.

## Geometry

Swap two elements of a transcendence basis of $\mathbf C/k$ and extend
the swap to an automorphism $\sigma$ of $\mathbf C$. Choose a moved
element $t$ and put $s=\sigma(t)$. Define
$$
 G_t:T_{\mathbf C}\longrightarrow W,\qquad
 (x_1,x_2,x_3,w)\longmapsto (w-t)(x_1,x_2,x_3).
$$
There are two scheme maps $j_1,j_\sigma:W\to T_{\mathbf C}$. Both
substitute $x_a\mapsto x_a/(s-t)$ and $w\mapsto s$. On constants
$j_1^*$ acts by the identity and $j_\sigma^*$ by $\sigma$. Thus
$j_\sigma$ is a $k$-morphism. Generally it is not a $\mathbf C$-morphism.
They satisfy
$$
 p j_1=p j_\sigma,\qquad
 G_tj_1=1_W,\qquad
 G_tj_\sigma:W\to\operatorname{Spec}\mathbf C\xrightarrow{0_\sigma} W .
$$
The last identity uses $j_\sigma^*(w-t)=s-\sigma(t)=0$. The point
$0_\sigma$ sends all three coordinates to zero and scalars through
$\sigma$. This is a change of the base field of the schemes. It is
separate from conjugation on $\mathbf Q_\ell(\sqrt\ell)$ in note 0095.

Let $D=j_1^*-j_\sigma^*$. Both lifts give the same answer on classes
descending through $p$, so $Dp^*=0$. Positive-degree cohomology vanishes
on $\operatorname{Spec}\mathbf C$, hence $DG_t^*=1$. The first map in
the splitting is $G_t^*$ followed by the quotient map. The second is
induced by $D$. In particular $G_t^*a$ descends if and only if $a=0$.
This last criterion uses just the indicated family of pullbacks.

## Lean declarations

All names use the prefix `HodgeConjecture`. The three geometry modules
use no cycle or realization calculations.

* [ComplexParameter](../../HodgeConjecture/Geometry/ComplexParameter.lean)
  constructs `base`, its countability and algebraic and separable
  closedness. `exists_move` gives $\sigma,t$ with $\sigma|_k=1$ and
  $\sigma t\ne t$. The subsequent argument uses only the resulting
  ring endomorphism.
* [AffineSpaceBaseChange](../../HodgeConjecture/Geometry/AffineSpaceBaseChange.lean)
  constructs `affine`, `structureMap` and `projection`. The theorem
  `isPullback` checks the cartesian square on schemes by polynomial
  evaluation. The structure map is quasi-compact and quasi-separated.
* [ConjugateSlices](../../HodgeConjecture/Geometry/ConjugateSlices.lean)
  proves `lift_projection`, `lift_contract_left` and
  `lift_contract_right` on the iterated polynomial three-space of note
  0097 and the four-variable ring `MvPolynomial (Fin 4) ℂ`.

[SpaceDescent](../../HodgeConjecture/Realization/Etale/SpaceDescent.lean)
uses `EtaleRuling.smallPull`, the scheme pullback transported through
`EtaleTate.stageEquiv`. Write $i=d+1$. The following names are in
`EtaleRuling`.

| Declaration | Checked content |
|---|---|
| `fieldPull_le_ker` | $\operatorname{im}p^*\subseteq\ker D$ when $\sigma$ fixes $k$. |
| `sliceDifference_contract` | $DG_t^*=1$ when $\sigma t\ne t$. |
| `contract_mem_range_iff` | $G_t^*a\in\operatorname{im}p^*$ iff $a=0$ under both conditions. |
| `space_retract_field_quotient` | The split injection above for every $d,n$, with the two parameters constructed internally. |
| `space_countable_of_field_quotient` | Countable cokernel implies countable $H(W)$. |
| `space_subsingleton_of_fieldPull` | Surjective $p^*$ implies $H(W)=0$. |
| `fieldPull_surjective_of_invariance` | Specialization of a supplied separably closed field invariance theorem with all geometric and coefficient hypotheses checked. |

The input to the earlier plane argument is obtained exactly as follows.

```lean
example (ℓ : ℕ) [Fact ℓ.Prime] (h : Function.Surjective (fieldPull ℓ 2 1)) :
    Countable (smallH ℓ 2 space 1) :=
  space_countable_of_fieldPull ℓ h
```

No information on the cardinality of $H(T_k)$ is needed.

## Derived-category interface

The Galois repository's optional AffineK0 project pins
[Axiom/Stacks at f56a316](https://github.com/AxiomMath/Stacks/tree/f56a316ddf7a930906d88b78d6f9a2668cffd0cf).
It matches Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
The relevant upstream declaration is
[`Stacks.EtaleCohomology.bijective_etaleCohomology_pullback_of_isSepClosed`](https://github.com/AxiomMath/Stacks/blob/f56a316ddf7a930906d88b78d6f9a2668cffd0cf/StacksFrontier/AlgebraicGeometry/EtaleCohomology/SmoothBaseChange/SeparablyClosedFieldInvariance.lean#L72-L85).
The source was inspected. This theorem has not been imported, recompiled
or axiom-audited in Hodge. A scan of its local imports found over 13,000
required Stacks modules without compiled objects. No new package or axiom
was added.

[DerivedFieldPull](../../HodgeConjecture/Realization/Etale/DerivedFieldPull.lean)
proves `extPlusEquiv` and `smallPlusEquiv`. With $Z$ the constant integer
sheaf and $A$ the roots of unity sheaf the latter identifies
$$
 H(Y)\simeq\operatorname{Hom}_{D^+(Y_{\mathrm{ét}})}(Z[-i],A).
$$
Mathlib's `Plus.singleFunctor C i` places its input in cochain degree
$i$. The pinned theorem quantifies over every integer `q` and uses
`Plus.singleFunctor _ (-q)` in its source. Use **`q = -2`** for $H^2$.
The audit checks the concrete source complex with index `-(-2 : ℤ)`.

`rootsHomology_killed` shows the homology sheaves of the degree-zero
coefficient complex are killed by $\ell^n$. `rootsHomology_local` gives
the local annihilator condition on the maximal sieve, including
invertibility of the integer in $\Gamma(\operatorname{Spec} k,\mathcal O)$.

For the remaining comparison let $L$ be the derived inverse image, with
$e_Z:Z_{\mathbf C}[-i]\simeq LZ_k[-i]$ and $e_A:LA_k\simeq A_{\mathbf C}$.
Write $c_Y$ for `smallPlusEquiv`. The square required by
`smallPull_surjective_of_derived` is

$$
\begin{array}{ccc}
H(T_k)&\xrightarrow{\quad p^*\quad}&H(T_{\mathbf C})\\
\downarrow c_{T_k}&&\downarrow c_{T_{\mathbf C}}\\
\operatorname{Hom}(Z_k[-i],A_k)&
\xrightarrow{\ \alpha\mapsto e_A\circ L(\alpha)\circ e_Z\ }&
\operatorname{Hom}(Z_{\mathbf C}[-i],A_{\mathbf C}).
\end{array}
$$

The Lean proof transports surjectivity across this square. [Note 0099](0099-pullback-on-finite-tate-cohomology.md)
now proves the comparison directly on extensions and uses compatibility
with shifts to transport surjectivity from the derived category. The
proof no longer requires the displayed square as a hypothesis.

## Verification

On 2026-12-30, `LEAN_NUM_THREADS=1 make LAKE='lake --no-cache' check-plane-injection`
passed on Lean 4.35.0. There were 359 layer checks, a 4,297-job build,
22 examples, 66 named declaration checks and ten proof-dependency
checks. The [audit](../PlaneInjectionVerification.lean) permits only
`propext`, `Classical.choice` and `Quot.sound`. It checks that
countability from field descent uses both lift identities, the moved
parameter and point vanishing. It excludes the earlier countability
argument on the plane, the singular calculation and the four line
and surface bounds from this step.
