# Complementary clopen Chow groups and cycle classes (2026-12-21)

## Handoff

The algebraic result is in `08521297d52a671bf5d207da150795183471a8da`.
Import `HodgeConjecture.Cycles.ClopenChow` for this result alone.
The comparison and regression suite are in `a99a5210db1e83a9296681b47e168d2a0b16695f`.
Use `HodgeConjecture.Realization.Chow.Clopen` for general split targets,
`HodgeConjecture.Realization.Betti.Clopen` for the independent Betti splitting,
or `HodgeConjecture.Realization.ClopenCycleClass` for the combined theorem.
The [focused verification](../ClopenChowVerification.lean) lists each audited name.

This is an auxiliary result for the [Hodge program](../TARGET_BRIDGE.md).
Galois retains the collision and discrete finite étale specializations. No
collision model, finite-cover transfer data, or HodgeH adapter is imported
by the new modules.

## Exact algebraic statement

The declarations in `HodgeConjecture.ClopenChow` use the following context.

```lean
open AlgebraicGeometry CategoryTheory HodgeConjecture
open HodgeConjecture.SchemeCycles HodgeConjecture.ClopenChow
universe u
variable {U V Y : Scheme.{u}} (δ : DimensionFunction Y)
  (i : U ⟶ Y) (j : V ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
  (h : Set.range i.base = (Set.range j.base)ᶜ) (n : ℤ) [IsNoetherian Y]
```

The exact output types, after inserting the two
`openImmersion_isNoetherian` instances, are

```lean
chowEquiv δ i j h n :
  ChowGroup δ n ≃ₗ[ℤ]
    ChowGroup (δ.comapOpenImmersion i) n × ChowGroup (δ.comapOpenImmersion j) n

rationalChowEquiv δ i j h n :
  RationalChowGroup δ n ≃ₗ[ℚ]
    RationalChowGroup (δ.comapOpenImmersion i) n ×
    RationalChowGroup (δ.comapOpenImmersion j) n
```

This is a degreewise graded equivalence. The finite product represents the
binary direct sum. There is no structural base field, common component,
reducedness, nonemptiness, smoothness, pure dimension or positivity condition.
For a literal coproduct use `coprod.inl`, `coprod.inr` and
`(isCompl_range_inl_inr U V).symm.compl_eq.symm`. The statements mentioning
pushforwards use closed-immersion instances. Obtain them locally from the
same data with

```lean
letI := ClopenChow.isClosedImmersion i j h
letI := ClopenChow.isClosedImmersion j i (ClopenChow.complementary_symm i j h)
```

For either coefficient ring, write rᵤ, rᵥ for the existing open restrictions
and pᵤ, pᵥ for the existing closed-immersion pushforwards. Write Pᵤ = pᵤ rᵤ
and Pᵥ = pᵥ rᵥ. The following table gives the checked algebraic formulas.
A theorem stated for one inclusion applies to the other with the same
hypotheses. To reverse an ordered pair use `complementary_symm i j h`.

| Formula | Integral declaration | Rational declaration |
| --- | --- | --- |
| pᵤ with its induced grading | `chowPush` | `rationalChowPush` |
| z ↦ (rᵤ z, rᵥ z) | `chowEquiv_apply` | `rationalChowEquiv_apply` |
| (x,y) ↦ pᵤ x + pᵥ y | `chowEquiv_symm_apply` | `rationalChowEquiv_symm_apply` |
| rᵤ pᵤ = 1 and rᵥ pᵥ = 1 | `chowRestriction_push_self` | `rationalChowRestriction_push_self` |
| rᵤ pᵥ = 0 and rᵥ pᵤ = 0 | `chowRestriction_push_cross` | `rationalChowRestriction_push_cross` |
| Pᵤ = pᵤ rᵤ | `chowProjector` | `rationalChowProjector` |
| Pᵤ² = Pᵤ | `chowProjector_idempotent` | `rationalChowProjector_idempotent` |
| Pᵤ Pᵥ = 0 | `chowProjector_mul` | `rationalChowProjector_mul` |
| Pᵤ + Pᵥ = 1 | `chowProjector_add` | `rationalChowProjector_add` |
| CHₙ(∅) = 0, assuming `[IsEmpty Y]` | `chowGroup_subsingleton` | `rationalChowGroup_subsingleton` |

For integral homogeneous cycles c,d, `rationallyEquivalent_iff` proves
c ∼ d exactly when both pairs of graded restrictions are rationally
equivalent. For a homogeneous rational cycle c,
`mem_rationalPrincipalRelations_iff` tests membership in the rational
principal-relation submodule exactly by membership on both pieces. Apply
it to c − d for equality of rational classes.
`rationalChowEquiv_rationalize` says that restriction to the pair commutes
with `chowRationalize` on each coordinate. No injectivity of that map is used.

### Reuse and proof

The coefficient identity `restriction_push_self i R c` holds for any semiring
R, any scheme and any single open and closed immersion. It generalizes the
private rational calculation in [SplitDoubleCoverChow](../../HodgeConjecture/Realization/Chow/SplitDoubleCover.lean).
The open closure of an integral support is its closed image by the generic
point formula. Then `closedImmersionPushforward_apply_image` gives the original
coefficient. The open and closed gradings agree by
`DimensionFunction.comapOpenImmersion_eq_comapClosedImmersion`.
The subobjects used here retain their given scheme structures.

The quotient maps already prove relation preservation using
`principalRelations_le_comap_openRestriction`,
`principalRelations_le_comap_closedImmersionPushforward` and their
`rationalPrincipalRelations` counterparts. The two exactness inputs are
`range_chowClosedPushforward_eq_ker_chowOpenRestriction` and
`range_rationalChowClosedPushforward_eq_ker_rationalChowOpenRestriction`
from [ChowLocalization](../../HodgeConjecture/Cycles/ChowLocalization.lean).
They apply in both orders. In `splitOfExact`, the class z − pᵥ rᵥ z lies
in ker rᵥ = im pᵤ. Applying rᵤ to a lift identifies that lift with rᵤ z.
This proves reconstruction. No additional localization premise or new
cycle quotient is needed. The proof uses no general injectivity assumption on closed pushforward.

## Realizations and the remaining input

For any ℚ-linear map L from the ambient rational Chow group,
`ClopenChow.map_reconstruct` proves L(Pᵤ z) + L(Pᵥ z) = L(z).
For arbitrary ℚ-modules and an independently supplied e : C ≃ₗ[ℚ] A × B,
let a : CHₙ(U)ℚ →ₗ[ℚ] A and b : CHₙ(V)ℚ →ₗ[ℚ] B. The abbreviation
`Component` denotes the original component quotient.
`ClopenChow.glue` gives L with

- e(L z) = (a(rᵤ z), b(rᵥ z)) by `glue_restrict`.
- L(pᵤ x) = e⁻¹(a x, 0) and L(pᵥ y) = e⁻¹(0, b y) by
  `glue_push_left` and `glue_push_right`.
- e(L(Pᵤ z)) = ((e(L z))₁, 0) and e(L(Pᵥ z)) = (0, (e(L z))₂)
  by `glue_projectors`, stated using e⁻¹.

`glue_unique` identifies any independently defined L satisfying the two
restriction equations with this map. This isolates the remaining comparison
for an existing ambient realization. It also allows the two component
targets to have different degrees, as can happen for a fixed cycle dimension
on components of different dimensions.

For `{U V Y : Scheme.{0}}`, `p : Y ⟶ Spec (.of ℂ)`, the two open immersions,
the complement equality h above and any `m : ℕ`, `HodgeConjecture.ClopenBetti.cohomologyEquiv p i j h m`
has type

```lean
SchemeBetti.Cohomology p m ≃ₗ[ℚ]
  SchemeBetti.Cohomology (i ≫ p) m × SchemeBetti.Cohomology (j ≫ p) m
```

This result needs no Noetherianity or Chow data. Its coordinates are
`SchemeBetti.pullback (y := p) i rfl m` and the analogous pullback for j
by `cohomologyEquiv_fst` and `cohomologyEquiv_snd`. The proof uses
`range_complexPoints`, `pullback_prod_bijective`, `restriction_isIso` and
`isZero_of_isEmpty`. Mayer–Vietoris for the disjoint open images has zero
intersection cohomology, including in degree zero.

With the Chow hypotheses restored and a,b landing in these component Betti
groups at the **same** m, `ClopenBetti.cycleClass` specializes gluing.
`cycleClass_restrict`, `cycleClass_unique` and `cycleClass_push` give the
two pullback equations, uniqueness and the two extension-by-zero equations.
The component cycle-class maps remain inputs. The splitting leaves the
codimension convention and the choice of m to the caller. Identifying a pre-existing
ambient map needs its two restriction equations. The construction supplies
neither general purity nor a geometric cycle class on arbitrary components.
The projectors act on Chow groups. No convolution identity, prescribed
Hodge class generation, or new Hodge-conjecture case follows.

## Provenance and checks

The starting revision is `72773bc9f7443e36602e85ec9643975fc927e22c`, which records
[the independent HodgeH adapter check](../HodgeHAdapters/BUILD_RECORD.md)
for `83cc782df431af0b0e2ea95c817d3076ebfc7ae0`. The pinned main library
uses Lean `v4.35.0` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
No new external dependency was introduced. Relevant earlier file revisions
are `ce08402a1ef716affdc7c7160272370c1857f50c` for localization and grading,
`76629feb3b84f42c0c7b73732c6c3cf748a40360` for Mayer–Vietoris and
`6e73305051c76345117b51026461393d3ef33bbe` for the split cover and P¹ map.

The [test file](../ClopenChowVerification.lean) checks a binary coproduct
with independent sources, the full and empty pair in each order, and both
products of projectors. In `HodgeConjecture.ClopenChowVerification` it also
proves two agreement theorems.

* `splitDoubleCover_agrees` holds for a field k, a Noetherian X, any locally
  finite type structure map X → Spec k and any integer n. Composing the
  general rational equivalence with the two established structural regradings
  gives `SplitDoubleCoverChow.chowEquiv k p n`.
* `splitP1_cycleClass_agrees` uses the original independent split-cover
  Betti comparison and the regraded P¹ base cycle classes in Chow degree
  zero and cohomological degree two. Their gluing equals
  `ProjectiveLineDoubleCoverCoverage.upstairsCycleClass` as a linear map.

All 48 public declarations across the four new modules and both agreement
theorems passed `Lean.collectAxioms`. Each reported exactly `propext`,
`Classical.choice` and `Quot.sound`.

Local verification on 2026-12-21 used the existing pinned build cache.

- `LEAN_NUM_THREADS=1 make check-clopen-chow` passed all 179 import
  checks, the two focused Lake builds, the regression examples and the
  50 declaration audits.
- `LEAN_NUM_THREADS=1 make check-integration` passed the 5,474-job
  default build and `research/Verification.lean`. All eleven new headline
  declarations resolved through the root import.
- A proof-gap scan excluding comments and quoted strings found no
  `sorry`, `admit` or `axiom` in 799 files covering the library, root,
  `Solution.lean` and the focused verification. The build still reports
  the two existing statement placeholders in `Challenge.lean` and earlier
  style and deprecation warnings. The new proofs use neither placeholder.

These checks cover the local checkout. Clean-clone CI and human release
review remain separate.
