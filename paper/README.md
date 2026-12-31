# Canonical manuscript

The single current manuscript is:

- [`main.tex`](main.tex), *Galois Correspondences and the Hodge Conjecture*.
- [`main.pdf`](main.pdf), the compiled manuscript.

The six main sections cover the target and graph-projector equivalence,
Galois projectors, boundary geometry, graph calculus, split realization with
projective-line checkpoints, and coverage. Three appendices hold the detailed
proofs, split calculations, and Lean declaration crosswalk. They build into
the same PDF.

Section 1 introduces the collision diagram from *Galois Obstruction Theory*
and explains the role of the marked sheet in the prescribed-class problem.
Section 1.6 proves the [clopen Chow and Betti comparisons](../research/working/0070-clopen-chow.md)
and the [support criterion for restriction to all opens](../research/working/0071-open-cycle-class.md).
It continues with [construction from supported generators](../research/working/0072-ambient-realization.md)
in Theorem 1.12, top-dimensional normalization in Proposition 1.13, and
representability on a fixed closed support in Corollary 1.14.
Section 1.7 computes both squares for the split projective line and explains
why swapping the two Betti outputs fails. Appendix A proves the localization step. Appendix C separates the
[degree-zero HodgeH package](../research/HodgeHAdapters/README.md) from the
[mathematical and software sources](../research/SOURCE_LEDGER.md#galois-obstruction-theory-and-the-clopen-comparison).

Section 2.4 constructs the full residual and proves generation by
quadratic and cubic products of differences. Section 5.2 gives the split
Chow calculation and the criterion for detection and matching.
Section 5.3 follows the [graph of conjugation](../research/working/0073-lagrangian-rulings.md)
from the local sign calculation in Theorem 5.8 to the
[quadric specialization kernel](../research/working/0074-quadric-specialization.md)
in Theorem 5.9. The [parity table](../research/working/0005-semantic-parity-cleanup.md#residual-generation-and-quadric-specialization)
links these results to the [optional Galois import](../research/GaloisResidual/README.md)
and its separate checks.
Section 5.4 follows the [fixed toric vertices](../research/working/0081-toric-fixed-vertices.md)
through their [rational curves](../research/working/0082-vertex-transport.md)
to the [graph operators](../research/working/0086-graph-flips.md)
and [two projection degrees](../research/working/0087-generic-fiber.md).
Section 5.5 compares the [fixed diagonal](../research/working/0088-etale-diagonal.md)
on the two sites and in the two realizations. The
[Kummer class](../research/working/0090-kummer-line.md) of the Laurent
transition gives the normalization on both rulings. The
[collision test](../research/working/0091-quadric-collision.md)
reduces the surface estimate to one equality on restrictions of
classes in the diagonal kernel. The [boundary comparison](../research/working/0093-kummer-sign.md)
fixes the sign using the ordered cover and the Laurent coordinate.
The [transition quotient](../research/working/0094-transition-chern.md)
identifies the integral Chern images in scheme de Rham and étale cohomology
and matches the class of infinity.
The [Kummer coordinates](../research/working/0092-kummer-charts.md)
identify the signed line inside the chart kernel at every finite level,
on the inverse limit and after scalar extension. The
[coefficient calculation](../research/working/0095-coefficient-extensions.md)
gives the combined fixed locus, whose [quotient by the signed line](../research/working/0096-twisted-quotient.md)
records the residual Kummer obstruction. The [two slice diagrams](../research/working/0097-plane-injectivity.md)
show why a nonzero plane class would separate all complex parameters. The
[parity table](../research/working/0005-semantic-parity-cleanup.md#toric-vertices-graph-degrees-and-the-étale-diagonal)
records the countability hypothesis in Lean. The manuscript obtains it
from finiteness of ordinary étale cohomology on affine three-space.
Section 6 links common
fixed functionals to [corrected variations](../research/working/0080-restricted-variations.md).

The target section includes finite harmonic class certificates and their
normalized-descent corollary. The realization section retains the actual
product fiber Chow--Betti equivalence and its harmonic coordinate control.
The original circle and projective-line covers also give a finite quotient
comparison preserving the ordinary cycle map and geometric Hodge target.

The theorem hypotheses stay in the manuscript; working proof-status and gap
records are maintained in [`research/GAP_MAP.md`](../research/GAP_MAP.md) and
the [semantic-parity queue](../research/working/0005-semantic-parity-cleanup.md).

The earlier Paper I and Paper II sources and PDFs are preserved in
[`research/archive/manuscripts/`](../research/archive/manuscripts/README.md).
They are historical snapshots and are excluded from the current build and
release checks.

Build from this directory with:

```bash
latexmk -pdf main.tex
```

The current bibliography is [`references.bib`](references.bib).
[`hodgealpha.bst`](hodgealpha.bst) retains the standard `alpha` style,
with its permitted local rename and a single functional change: same-label
disambiguation continues `a,…,z,aa,ab,…` rather than overflowing into
punctuation after 26 entries. This accommodates the Stacks references
without changing corporate authorship or publication dates. The original
style's copyright and redistribution notice are retained in the file.
The manuscript contains no separate license assertion.
