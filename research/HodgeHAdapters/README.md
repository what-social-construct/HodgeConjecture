# Degree-zero adapters for `New.Variety.HodgeH`

This independent research package identifies ordinary evaluation of the actual
upstream `New.Variety.HodgeH` in degree zero. It uses GRH's Ext group on
square-zero tests, its relative free abelian functor, and its Grothendieck
symbol directly. The adapters do not replace those upstream definitions.

The package sits beside the main HodgeConjecture library. It does not change
that library's dependency pins, default exports, de Rham interfaces, or native
Betti interfaces. A comparison with those interfaces remains separate work.

All adapter declarations use namespace `HodgeConjecture.HodgeAdapters`; the
module prefix is `HodgeHAdapters`. This fresh namespace permits downstream
Galois code to import these exports alongside its older
`HodgeConjecture.HodgeDiagonal` helpers without duplicate declarations. There
is no dependency on the Galois package, so that downstream use creates no
package dependency cycle.

## The three degree-zero results

| Result | Declaration(s) under `HodgeConjecture.HodgeAdapters` | Assumptions and meaning |
| --- | --- | --- |
| Affine evaluation | `affineHodgeZeroEquiv`, `evaluate_affine`, `affineHodgeZeroEquiv_natural` | For a field `k` and a formally unramified `k`-algebra `A`, ordinary evaluation identifies `HodgeH (freeAb.obj (reprBy A)) 0` additively with `A`. Evaluation at every algebra point agrees with evaluation of the resulting regular function. Naturality compares formally unramified source and target algebras. |
| Forgetting support | `relativeHodgeZeroEquivKer`, `representedRelativeHodgeZeroEquivKer`, `representedRelativeHodgeZeroEquivKer_val` | For a represented omitted subfunctor, with a compatible representation square for `q : A ⟶ D` and both algebras formally unramified, support forgetting is the inclusion of the additive kernel of `q` into `A`. The statement applies in particular to a supplied clopen complement. |
| Empty Grothendieck symbol | `evaluateRelative_symbolClass_zero` | Over any field, the actual upstream degree-zero `symbolClass` evaluates to `1` at every ordinary algebra point of affine zero-space. |

The first result is an additive equivalence; no multiplication on the Ext
object is introduced here. The evaluation theorem allows arbitrary target
algebras. The kernel result also has a linear version before passing to
represented coordinate rings.

`HodgeHAdapters.Verification.surjective_represented_complement_forget` derives
formal unramifiedness of `D` from that of `A` when `q` is surjective, and states
the support-forgetting square as an equality of additive homomorphisms. It
requires the actual representation and compatibility square; a surjective
algebra map by itself does not supply a clopen complement.

`evaluateRelative_eq_one_of_localSymbol` and
`evaluateRelative_diagonal_eq_one` compute the value of a supplied normalized
local or diagonal symbol. The diagonal condition and upstream
`New.Variety.exists_diagonal_class` retain their characteristic-zero and atlas
hypotheses; the empty-symbol and supplied local-symbol computations require
only a field. These adapters do not construct atlas data or prove
that arbitrary formally unramified functors have such an atlas. Collision
and field-pair specialization remains in Galois.

## Frozen dependencies

| Dependency | Pin |
| --- | --- |
| Lean | `leanprover/lean4:v4.35.0` |
| GRH | [`72fead102f663d5c7a407964a13dc0cf9d977207`](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207), subdirectory `grh` |
| Mathlib, transitive | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Original Galois handoff | [`2563b3854cf5b97b69be9619be5431564057ded1`](https://github.com/what-social-construct/galois-obstruction-theory/tree/2563b3854cf5b97b69be9619be5431564057ded1/research/HodgeDiagonal) |

The frozen `lake-manifest.json` retains the handoff's resolved git revisions
and removes its Galois path dependency. It is independent of the enclosing
HodgeConjecture package's manifest.

## Verification

Run inside this package:

```sh
lake build
lake env lean HodgeHAdapters/Verification.lean
```

The verification module checks the upstream objects and exported declaration
names, proves the surjective coordinate-map instance of the support square,
and audits eleven distinct declarations. Each audit rejects any axiom
outside `propext`, `Classical.choice`, and `Quot.sound`. The audit includes
the three requested results and their naturality or support-forgetting
identities. `provenance.json` records source and artifact hashes; compiler
results and the checked publication commit appear in [BUILD_RECORD.md](BUILD_RECORD.md)
and the machine-readable [verification report](verification-report.json).

## Refreshing from the handoff

The six generic source files are copied from the original handoff and its two
generic Galois helpers. Only import paths and the namespace are renamed during
export. Any source fixes relative to the pinned handoff are recorded in
`source-patches.diff`, and the baseline, working-source, and exported SHA256
hashes appear in `provenance.json`.

Given a Galois tree containing the checked source fixes and a local Galois git
repository containing the pinned original commit:

```sh
python3 scripts/refresh_exports.py \
  --source /path/to/checked-galois-tree \
  --baseline-repo /path/to/galois-git-repository
```

Pass `--verification-source /path/to/HodgeHandoffVerification.lean` to refresh
the original-namespace verification template as well. Refreshing regenerates
source exports and provenance; compiler verification is a separate step.
