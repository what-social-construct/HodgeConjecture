# Linux verification

Use a trusted checkout on a persistent Linux worker with Bash, Git, Python 3,
elan, a C toolchain, curl, zstd, GNU coreutils and util-linux (for `flock`).
Both jobs use Lean 4.35.0 and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. They default to two Lean
threads. Set `LEAN_NUM_THREADS` to suit the machine. Keep the Lake build
directories between runs. Both scripts write a fresh log directory per run
and exit on failure. Run these commands from the research repository root.

## Conditional Hodge submission

Point the script at the separate geometric candidate checkout. This job
needs working Bubblewrap with network namespace isolation and the pinned
Lean toolchain's external checkers.

```sh
candidate=../HodgeConjecture-Formalization
bash scripts/verify_submission_linux.sh --check-inputs "$candidate"
bash scripts/verify_submission_linux.sh "$candidate"
```

The first command works offline on macOS too. The second builds the candidate,
compares the Challenge and Solution types and audits the axioms of both the
linear criterion and the geometric application. It then runs sandboxed
`lake comparator --paranoid` on `HodgeConjecture.Specialization.descent`
alone. The logs live in the candidate's `.lake/submission/`. No Stacks
checkout or field-invariance proof is needed for this job.

## Optional field-invariance proof

This independent research job needs the full Hodge research sources including
`FieldPullExact`, `PlaneInjection` and both Lean files in this directory.
Use a worker with ample RAM, disk and time for both Lake trees. The selected
Stacks theorem alone has a large transitive dependency graph.

```sh
bash scripts/verify_field_invariance.sh
```

The script fetches Axiom/Stacks at
`f56a316ddf7a930906d88b78d6f9a2668cffd0cf` into
`$XDG_CACHE_HOME/hodge-field-invariance/` (default cache root `~/.cache`).
To reuse a clean checkout, set `STACKS_DIR` to its absolute path.
With that variable set, an offline preflight is available on either OS.

```sh
STACKS_DIR=/path/to/pinned-stacks bash scripts/verify_field_invariance.sh --check-pins
```

The full job builds the named Hodge and Stacks targets and then checks
[FieldInvariance.lean](FieldInvariance.lean) against actual upstream imports.
[VerifyFieldInvariance.lean](VerifyFieldInvariance.lean) supplies the upstream
isomorphism and bijectivity theorem, deduces countability, injectivity on
the affine plane and bijectivity for the two Kummer classes, and rejects
any axiom outside `propext`, `Classical.choice` and `Quot.sound`.
Only a successful full run verifies that last step against the pinned proof.
The logs and optional local interface build live in
`.lake/field-invariance/`. Rerun the command after an interruption to
reuse Lake's completed modules.
