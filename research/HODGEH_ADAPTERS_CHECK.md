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
`Etale.RelativeChains`, and `Hodge.DiagonalClass` are checked one at a time by
Lake. CI may reuse GRH build artifacts under an exact cache key containing the
runner OS and architecture and the Lean, GRH, and Mathlib pins. Artifacts are
restored only after the pinned dependency sources have been verified. The cache
is eligible for saving after all 28 upstream targets succeed, including when a
later adapter check fails; adapter artifacts are not cached by this mechanism.
No Galois collision specialization is built, and no upstream `HodgeH` or symbol
definition is substituted. Source and proof-checking settings remain unchanged.

The six copied generic modules are checked serially. An adapter failure is
recorded while independent targets continue: `NormalizedSymbol` is still checked
after an `AffineEvaluation` failure if `Evaluation` succeeded, while
`RelativeEvaluation` is skipped when its affine dependency failed. The first
adapter error determines the failed overall result after available targets have
been checked. Setup and upstream failures stop the check immediately. Only when
all adapters succeed does the checker build the `HodgeHAdapters` library and
`HodgeHAdapters.Verification`, then run the verification probe directly to capture
its output even if compilation was cached.

The probe checks exported names under `HodgeConjecture.HodgeAdapters`, proves the
surjective coordinate-map support-forgetting square, and rejects axioms outside
`propext`, `Classical.choice`, and `Quot.sound` for eleven distinct declarations.
The checker requires all eleven expected success messages; these audits are not
reported as completed if an adapter failed. Before reporting success, the final
integrity check repeats the dependency, committed-artifact, and provenance checks.

To reproduce after installing elan, run from this verification checkout with a
fresh work path:

```sh
LEAN_NUM_THREADS=2 python3 scripts/check_hodgeh_adapters.py \
  --checkout "$PWD" \
  --work-dir /tmp/hodgeh-adapter-provenance \
  --log-dir /tmp/hodgeh-check-logs \
  --grh-cache-dir /tmp/hodgeh-grh-build-cache
```

The workflow uses a standard `ubuntu-24.04` runner, a read-only token, no secrets,
and pinned official checkout, cache, and upload-artifact actions. Logs, pins,
hashes, regeneration status, and any axiom output are uploaded for seven days even
when a command fails. It performs no repository or branch writes.
