# Current records and dated checkpoints

Drafts here may be mathematically or bibliographically incomplete. Promote a
draft to `../queue/` only after every claim has an entry in the claim ledger,
every imported mathematical input has an exact source, and the release
checklist passes.

## Current authority

Start with [the target bridge](../TARGET_BRIDGE.md). Use `../GAP_MAP.md`
for the detailed mathematical gap, `../CLAIM_LEDGER.md`
for exact theorem scope, and the single `../../paper/main.tex` for the
manuscript. Do not combine old checkpoint descriptions into a proof plan.

- `0005-semantic-parity-cleanup.md` is the canonical pruning and notation
  registry; deferred compatibility and human review gates remain explicit.
- [0100-geometric-criteria.md](0100-geometric-criteria.md) records the
  component cycle map, comparison on every projective variety, the
  remaining opposition and period tests, and the two geometric checks.
- [0099-pullback-on-finite-tate-cohomology.md](0099-pullback-on-finite-tate-cohomology.md)
  identifies pullback on extensions and proves the coefficient comparison.
  One derived surjectivity input suffices for countability.
- [0098-countability-by-field-descent.md](0098-countability-by-field-descent.md)
  recovers three-space cohomology from two lifts of a slice. It proves
  countability on paper and isolates the field-extension map in Lean.
- [0097-plane-injectivity.md](0097-plane-injectivity.md) proves
  injectivity on the plane from countability on affine three-space.
  The finiteness theorem supplying that input remains external to Lean.
- [0096-twisted-quotient.md](0096-twisted-quotient.md) identifies the
  quotient by the signed line with a kernel on Tate modules. Failure
  requires exact order $\ell^n$ on one fixed affine plane at every level.
- [0095-coefficient-extensions.md](0095-coefficient-extensions.md)
  extends the signed ruling to arbitrary coefficient fields over
  $\mathbf Q_\ell$ and tests the remaining chart condition on the
  fixed locus of conjugation combined with ruling exchange.
- [0094-transition-chern.md](0094-transition-chern.md) identifies the
  two-chart transition quotient with étale unit cohomology and matches
  the scheme de Rham and integral étale Chern images on the same class.
- [0093-kummer-sign.md](0093-kummer-sign.md) proves equality of the
  chosen Kummer and Mayer–Vietoris generators, with the second ruling
  minus the first on the quadric.
- [0092-kummer-charts.md](0092-kummer-charts.md) identifies the two signed
  subgroups and computes the intersection of the chart and diagonal kernels
  at every finite level, integrally and over $\mathbf Q_\ell$.
- [0091-quadric-collision.md](0091-quadric-collision.md) counts the
  four-chart kernel and its signed part. Generation modulo $\ell$ is
  equivalent to one collision equality for classes in the diagonal kernel.
- [0090-kummer-line.md](0090-kummer-line.md) constructs the compatible
  Kummer class on the line and a nonzero signed class on the quadric.
  The full kernel theorem now needs just the surface estimate modulo $\ell$.
- [0089-etale-sites.md](0089-etale-sites.md) compares the big and small
  étale sites in all degrees and transports the two quadric hypotheses
  through the power maps to the small sites.
- [0088-etale-diagonal.md](0088-etale-diagonal.md) proves the signed
  étale ruling map is killed by diagonal restriction and split by a
  section. It compares the Betti vanishing line and isolates the two
  finite-level computations for the full étale statement.
- [0087-generic-fiber.md](0087-generic-fiber.md) proves both projection
  degrees descend on the quadric square by the weighted product formula
  on generic curves. It splits off the diagonal and retraction in Chow
  and identifies the limitation of this extension on the exchange graph.
- [0086-graph-flips.md](0086-graph-flips.md) realizes non-scalar label
  flips using the graph of a quadric retraction and reduces descent
  on the product to a projection-degree test on dominant carriers.
- [0085-algebraic-stability.md](0085-algebraic-stability.md) tests flips
  and reversal modulo the cycle image, recovers signed representatives
  under exact comparison and checks the two raw ruling cycles.
- [0084-toric-readings.md](0084-toric-readings.md) descends signed
  coordinates through a stable comparison kernel, identifies the
  graph readings on the quadric and tests a single corrected sample
  under stability of the algebraic preimage.
- [0083-alternating-lift.md](0083-alternating-lift.md) cuts out the
  alternating Chow correspondence and tests its image by exchange and
  linear readings. On the quadric the resulting lift agrees with the
  original representative before passing to rational equivalence.
- [0082-vertex-transport.md](0082-vertex-transport.md) determines
  transport within the fixed locus and joins opposite vertices by a
  finite rational curve. It computes the resulting Chow realization
  of both signs and tests its limitation on the quadric.
- [0081-toric-fixed-vertices.md](0081-toric-fixed-vertices.md) classifies
  simultaneous flip-fixed families and constructs the signed Chow
  projector on the split scheme of pairs. It records the stability and
  transport needed to use the projector at the Hodge target.
- [0080-restricted-variations.md](0080-restricted-variations.md) generates
  the intersection with the Hodge subspace by correcting the directions.
  It gives an exact ordered-edge test and a quadric cancellation example.
- [0079-common-fixed.md](0079-common-fixed.md) computes common fixed
  functionals and propagates algebraic lifts. It gives the exact separation
  test on split Chow correspondences and a one-ruling proof on the quadric.
- [0078-specialization-coverage.md](0078-specialization-coverage.md) tests
  coverage by common pullbacks and uses the ruling sum and cone contraction
  at the fixed Hodge target of the smooth quadric.
- [0077-residual-transport.md](0077-residual-transport.md) gives an exact
  criterion for a specialization kernel to equal the realized projector
  image. It proves the comparison and a restricted inverse on the quadric.
- [0076-quadric-ruling-transport.md](0076-quadric-ruling-transport.md) identifies
  the full two-sheet residual plane with divisor Chow, supported cohomology
  and absolute cohomology on the quadric. It computes transport on raw
  cycles and the two graph readings needed for the inverse.
- [0075-residual-probes.md](0075-residual-probes.md) constructs the full
  off-diagonal space in an optional package importing the Galois project,
  proves generation by difference products and gives an operator criterion
  for detection and algebraic realization.
- [0074-quadric-specialization.md](0074-quadric-specialization.md) identifies
  the conjugation graph with the vanishing cycle of a quadric surface,
  computes the specialization kernel and compares the two-label projectors.
- [0073-lagrangian-rulings.md](0073-lagrangian-rulings.md) compares
  regular torus fibers with the conjugation graph on P¹ × P¹, including
  the signed Chow class and unique lift to the union of two rulings.
- [0072-ambient-realization.md](0072-ambient-realization.md) records
  supported ambient realization, signed winding and the exact test for
  cycles on a closed support. [0071](0071-open-cycle-class.md) gives open
  naturality and [0070](0070-clopen-chow.md) gives the clopen splitting.
- [0058-chow-class-witness.md](0058-chow-class-witness.md) states the ordinary
  Chow witness obligation and the completed P¹ × P¹ rational Chow/Betti
  fiber-basis realization; arbitrary-class generation remains open.
- `0017-proof-spine-and-archive.md` records the checked declaration
  dependencies, physical archival, and the supporting role of the retained
  block/coordinate calculations. It is an audit, not a new Hodge proof.
- `0018-geometric-pair-input-audit.md` records the missing actual normalized
  cover, a deleted-ramification boundary model, and standalone algebraic
  controls for choosing a regular pair. It separates the available criteria
  from the next geometric design choice; the manuscript is unchanged.
- `0019-axiom-stacks-reuse-audit.md` compares the pinned Axiom Stacks release
  with the current cycle/Chow and normalization objects. It identifies flat
  pullback/degree and fixed inertia as reuse candidates, records overlap worth
  retaining and toolchain/import costs, and leaves compiled gap statuses intact.
- [0020-lean-4-35-migration.md](0020-lean-4-35-migration.md) records the current
  toolchain port, bounded finite-fiber backport, and validation scope.
- [0023-polynomial-derham-components.md](0023-polynomial-derham-components.md)
  records degree-zero polynomial invariance and the affine-component basis.
- [0024-affine-line-betti-comparison.md](0024-affine-line-betti-comparison.md)
  records actual complex points, the path/cocycle calculation and degree-zero
  comparison for the complex affine line.
- [0025-graph-chow-convolution.md](0025-graph-chow-convolution.md) records the
  resumed marked-Galois spine, actual graph Chow algebra and absolute-product
  comparison, keeping prescribed realization and class coverage open.
- `PALOMAR_FIXED_RING_HANDOFF.md` records the separate submission boundary.
- [0026-positive-degree-cycle-realization.md](0026-positive-degree-cycle-realization.md)
  records actual positive-degree cohomology, the nonzero ordinary Čech
  first-Chern construction and its original ordinary Chow-source map.
- [0027-projective-line-scheme-comparison.md](0027-projective-line-scheme-comparison.md)
  records actual sheaf forms, affine acyclicity and the derived P¹ comparison,
  with a separate ordinary Chow-source entry point and completed integration
  validation. Betti and general-variety comparisons remain open.
- [0028-projective-line-betti-inputs.md](0028-projective-line-betti-inputs.md)
  records actual P¹ complex topology, all-degree rational singular cochains
  and analytic scheme periods, with the singular H² comparison still open.
- [0029-small-singular-chains.md](0029-small-singular-chains.md) records actual
  barycentric subdivision, its local homotopy, finite-chain shrinking and
  the two-open small-chain comparison. Its full singular cohomology
  comparison is completed by 0031 below.
- [0030-hodge-derham-degeneration-audit.md](0030-hodge-derham-degeneration-audit.md)
  audits the missing general characteristic-zero degeneration theorem and
  the explicit premises of upstream reductions; no submission copy is made.
- [0031-singular-cohomology-mayer-vietoris.md](0031-singular-cohomology-mayer-vietoris.md)
  records exact rational dualization, the full/small cochain comparison and
  full singular Mayer–Vietoris with original continuous inclusion maps.
- `../bench/` holds the standalone matrix-restriction diagnostic outside
  active imports; this is not an obstruction in the intended target route.

## Dated proof checkpoints

The entries below document work at their stated dates. Later checkpoints
advance earlier ones; the current gap and claim ledgers take precedence.

- `0016-source-input-packages.md` separates the fixed-inertia premise,
  actual finite étale extension and automorphism restriction inputs, and
  rational-linear Chow exactness. It records their explicit conditional
  consumers, boundary-image defect theorem, and unchanged Palomar wrappers.

- `0015-split-galois-marked-comparison.md` records the actual split torsor
  and homogeneous sheet cover, the multiplicative residual Chow equivalence,
  actual diagonal embedding and Chow shear, and their marked Betti/Palomar
  comparison for the negative fundamental class. It separates that fixed
  class from class-dependent coverage using multiplicative residual rigidity.

- `0007-split-point-realization.md` records the first actual split-point scheme
  projector, its separate matrix coefficient calculation, the obstruction to
  restricting a full matrix algebra to sheets, and the formerly missing
  additive cycle realization, now proved in `0008`.
- `0008-split-span-cycle-realization.md` records the actual scheme-span
  coefficient map, its well-definedness on geometric classes, its
  multiplicativity and coproduct laws, and the point projector's
  geometric-source target square. Its genuine Chow/Betti identifications
  are advanced in `0011`--`0013`.
- `0009-split-span-additive-quotient.md` proves the exact finite
  point-decomposition kernel and the quotient-to-matrix algebra equivalence.
- `0010-split-integral-subschemes.md` classifies actual integral closed
  subschemes of finite split schemes and proves the absence of curves.
- `0011-split-zero-cycles.md` constructs zero-cycles on those actual
  subschemes, evaluates rational equivalence using the empty curve type,
  and identifies the resulting additive Chow groups by point coordinates.
- `0012-split-chow-composition.md` computes actual image and fiber
  multiplicities, constructs the cycle/Chow operations, and proves that
  geometric correspondence composition and action have their matrix laws.
  Its actual Chow endomorphism algebra is identified with the existing
  additive split-span quotient, preserving point generators.
- `0013-split-betti-cycle-class.md` constructs the actual complex-point
  topology, singular degree-zero cocycles, and the point-normalized
  cycle-class isomorphism. Pullback, cup product, and finite transfer give
  the cohomological correspondence action and its Chow intertwining.
  Its independent Hodge and Tate-block comparison is advanced in `0014`.
- `0014-split-hodge-tate-block.md` supplies the actual tensor
  complexification and independent effective degree-zero Hodge structure.
  On the actual scheme coproduct with one point, geometric Chow encoding
  and lower-left pullback detection instantiate the graph/Hodge/Palomar
  target interfaces, with the actual Betti action comparison proved.
  Its canonical marked-sheet residual/action bridge is advanced in `0015`.

## Archived plans

The old Paper II plan and companion review (`0001`), fixed-ring pruning plan
(`0002`), target plan (`0003`), boundary-program audit (`0004`), and unified
outline (`0006`) are preserved in
[`../archive/planning/`](../archive/planning/README.md). Their superseded
status statements and old relative links are historical, not current
instructions. Six retired Lean modules are separately preserved in
[`../archive/legacy-lean/`](../archive/legacy-lean/README.md).
