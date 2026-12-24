# Galois residual comparison

This optional Lean package imports both projects. It builds the
off-diagonal factor using the original Galois equivalence, then compares
its readings with split Chow correspondences, the geometric swap and
singular homology on the quadric. See [0075](../working/0075-residual-probes.md)
for the statements, proof ideas and scope.

## Reproduce locally

Keep `hodge-conjecture` and
[`galois-obstruction-theory`](https://github.com/what-social-construct/galois-obstruction-theory/tree/70f1621df8f5f4e40dd891aaa5901a232b53ca24) as siblings.
This package uses paths to the two local projects and the root Hodge
dependency cache. Both projects use Lean 4.35.0 and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. Prepare the ordinary
Hodge dependencies before running this optional target.
From the Hodge repository root run

```sh
LEAN_NUM_THREADS=1 make check-galois-residual
```

The build-only target is `make build-galois-residual`. Inside the
optional package use `import GaloisResidual`. The main Hodge lakefile,
its manifest and the degree-zero adapter package remain independent
of the sibling checkout.

## Inputs and verification

* The external revision is `70f1621df8f5f4e40dd891aaa5901a232b53ca24`.
  [check.py](check.py) verifies the 20 imported Galois source files and
  project configuration against that local Git revision. Independent
  edits to the companion manuscript do not affect this test.
* Hodge revision `7531ec8deedfd7e35c5afe6872d5ade957a22d39` adds the local
  chart, graph, two-sheet and general split Chow proofs. The specialization
  calculation they extend is at `b096c5f17980cd54d4eca9d306779cd40a0afec7`.
* The optional package and focused verification are at `e24634c17b097f2009f7375a85f4a809f3c6b090`.
  The check against the published Galois revision is at
  `34c05c627371880d8d4c9034c84aa94b39aca04a`.
  The [inventory](declarations.txt) includes 198 names in twelve proof
  files. The focused run passed 204 root layer checks, the 4,392-job
  package build and the axiom audit with the allowlist `propext`,
  `Classical.choice` and `Quot.sound`.
* [audit.py](audit.py) exposes private declarations from 367 project
  modules for the dependency traversal. It checks that the product
  equivalence originates in
  `GaloisObstructionTheory.Hodge.Collision.FiniteSeparableDecomposition`.
  It checks eight proof endpoints for required inputs and rejects the
  listed global spanning results. This checks use in proofs even where
  a larger file is imported. The earlier specialization computation
  and the imports as a whole still include spanning results.

## Reading order

1. [Intrinsic](GaloisResidual/Intrinsic.lean) and
   [OffDiagonal](GaloisResidual/OffDiagonal.lean) give the general
   unit, projection, extension by zero and separation by unequal pairs.
2. [Quadratic](GaloisResidual/Quadratic.lean) and
   [Cubic](GaloisResidual/Cubic.lean) prove generation over the base
   field by products of differences and the direct sum under reversal.
3. [Exclusion](GaloisResidual/Exclusion.lean) states the linear criterion
   and the sufficient symmetry hypothesis independently of the geometry.
4. [Flip](GaloisResidual/Flip.lean), [Graph](GaloisResidual/Graph.lean)
   and [Comparison](GaloisResidual/Comparison.lean) treat the two complex
   embeddings over the reals and the quadric application. No Galois
   umbrella import is needed. The projects share some Lean namespaces,
   so the narrower import list matters.
