# Pinned HodgeHAdapters CI check

The workflow `.github/workflows/hodgeh-adapters-check.yml` checks the independent
`research/HodgeHAdapters` package on branch `codex/hodgeh-degree-zero-adapters`.
It does not build the main HodgeConjecture library. A green run and its commit
are the verification record; preparing these files does not establish that the
Lean declarations compile.

The checker first fetches public Galois commit
`2563b3854cf5b97b69be9619be5431564057ded1` into temporary storage, applies the
committed `source-patches.diff`, and runs the committed `scripts/refresh_exports.py`
with the committed original-namespace `scripts/verification-template.lean`.
Every regenerated artifact listed in `provenance.json`, and the provenance file
itself, must match the committed package byte for byte. Galois is used only to
verify export provenance and is not a build dependency.

The actual package then compiles with Lean `leanprover/lean4:v4.35.0`, GRH
`72fead102f663d5c7a407964a13dc0cf9d977207` (`grh` subdirectory), and transitive
Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The checker downloads the
frozen Mathlib cache without running `lake update`, checks every materialized Git
dependency against the package's frozen manifest, and rejects tracked repository
changes. It records source and artifact hashes and the verification commit.

The 28 GRH modules in the actual import closure of `Hodge.Site`,
`Etale.RelativeChains`, and `Hodge.DiagonalClass` compile one at a time. The six
copied generic modules then compile serially, followed by the `HodgeHAdapters`
library target and `HodgeHAdapters.Verification`. A final direct Lean run replays
the verification probe so its output is captured even if compilation was cached.
No Galois collision specialization is built, and no upstream `HodgeH` or symbol
definition is substituted. Source and proof-checking settings remain unchanged.

The probe checks exported names under `HodgeConjecture.HodgeAdapters`, proves the
surjective coordinate-map support-forgetting square, and rejects axioms outside
`propext`, `Classical.choice`, and `Quot.sound` for eleven distinct declarations.
The checker also requires all eleven expected success messages. Its final
integrity check repeats the dependency, committed-artifact, and provenance checks.
A failed command stops the check and is retained as the first error.

To reproduce after installing elan, run from this verification checkout with a
fresh work path:

```sh
LEAN_NUM_THREADS=2 python3 scripts/check_hodgeh_adapters.py \
  --checkout "$PWD" \
  --work-dir /tmp/hodgeh-adapter-provenance \
  --log-dir /tmp/hodgeh-check-logs
```

The workflow uses a standard `ubuntu-24.04` runner, a read-only token, no secrets,
and the pinned official checkout/upload-artifact actions. Logs, pins, hashes,
regeneration status, and the final axiom output are uploaded for seven days even
when a command fails. It performs no repository or branch writes.
