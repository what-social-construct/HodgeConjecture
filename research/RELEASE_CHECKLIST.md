# Release checklist

Record a date, commit hash, and reviewer beside each completed item.
The boxes below are release sign-offs, so successful working-tree checks
recorded at the end of this file do not mark them complete before clean-clone
and human review.

## Formal integrity

- [ ] `lake build` succeeds from a clean clone at the pinned Mathlib revision.
- [ ] `rg -n '\b(sorry|admit|axiom)\b' HodgeConjecture --glob '*.lean'`
      returns no project proof gaps.
- [ ] The exact theorem names in the canonical manuscript still resolve.
- [ ] `lake env lean research/Verification.lean` succeeds.
- [ ] Every headline theorem is tested through the root import.
- [ ] The release commit contains all currently untracked source modules.

## Mathematical integrity

- [ ] A human expert has checked that each prose theorem matches its Lean
      quantifiers, typeclasses, structures, and explicit hypotheses.
- [ ] Packaged structures are not described as proved existence theorems.
- [ ] Each selected literature-input consumer prints its own precise premise;
      there is no blanket hypothesis or global source instance. The packages
      are not described as formalizations of the complete cited theorems.
- [ ] Free span algebras are not called Chow rings.
- [ ] Coordinate-ring idempotence is not conflated with convolution
      idempotence.
- [ ] A defect killed by generic restriction is a kernel element. Boundary
      image membership is attributed to the separate exactness premise and
      algebra restriction; the geometric map identification and vanishing
      are checked independently.
- [ ] `CompactifiedDeckGraphComparison` is described as supplied comparison
      data, not as a constructed compactification or Chow realization.
- [ ] `ConjugateBoundarySeparation`, its center/ramification realizations, and
      every global purity/gluing package remain visible hypotheses.
- [ ] The prescribed-target realization equality is supported by its actual
      comparison proof, not inferred merely from constructing a projector.
- [ ] Fixed-codimension, one-model/all-codimension, and all-varieties Hodge
      quantifiers are distinguished in every headline claim.
- [ ] The graph/Hodge-morphism compatibility and the Tate-block
      construction/detection maps are instantiated geometrically before an
      abstract graph-projector iff is called a theorem about a concrete
      variety.
- [ ] Finite-Galois coverage is presented only as a sufficient condition
      unless a separate factorization/generation theorem proves the reverse
      implication. The abstract rational marked-sheet block is distinguished
      from the actual finite-split Chow residual realization of A11m; neither
      supplies arbitrary class coverage. Subgroup averaging is not identified
      with pointwise selector multiplication.
- [ ] The marked-selector endpoint keeps the generic sheet algebra separate
      from the noncommutative compactified correspondence algebra.  Its
      lower-left conclusion is described as conditional on the residual map
      and action square, while surjectivity is required only for whole-
      operator cancellation. Geometric instances are claimed only where the
      residual map and square have actually been constructed, as in A11m.

## Sources and novelty

- [ ] Every literature input has an exact theorem/tag and a completed
      hypothesis match in `SOURCE_LEDGER.md`.
- [ ] A conditional submission explicitly states any unmatched source
      conclusion as a premise; it does not claim that the source theorem or
      its intended application has thereby been formalized.
- [ ] The closest formalization and mathematical literature has been searched.
- [ ] Any “first,” “new,” or “previously unknown” wording is supported.
- [ ] The title and abstract do not imply a proof or special case of the Hodge
      conjecture unless a concrete nontrivial case is actually derived.

## Reproducibility and submission

- [ ] Build the single canonical manuscript `paper/main.tex` to
      `paper/main.pdf`; historical files in `research/archive/manuscripts/`
      are preserved snapshots, not release build targets.
- [ ] The Challenge has no transitive project-source dependency. Any future
      local bundle is fully stated and auditable; matching Solution types
      preserve its explicit premises. See the current
      [Palomar handoff](working/PALOMAR_FIXED_RING_HANDOFF.md).
- [ ] Add an explicit repository license.
- [ ] Add author names, affiliations, acknowledgements, and contribution
      statements supplied by the authors.
- [ ] Add a citation file and archival identifier after the release is frozen.
- [ ] Tag the exact code version accompanying the manuscript.
- [ ] Archive the tagged release, then update the manuscript with its DOI.

Build observation for the current working tree on 2026-09-11:
the full default `lake build` completed successfully after the localized
fixed-ring descent, exact prime-inertia endpoint, Palomar wrappers, abstract
Hodge target/equivalence, marked Galois block and conditional realization,
compactified graph comparison, raw closure-defect calculus, and self-contained
conjugate-boundary separation modules were added (2795 jobs).  The separation
wrappers discharge the local side of the existing selector and subgroup-
projector extension criteria while leaving actual purity/gluing explicit. The
only build warnings are the two deliberate statement holes in
`Challenge.lean`; there are no `sorry`, `admit`, or project-level `axiom`
tokens under `HodgeConjecture/`.  `research/Verification.lean`, JSON parsing of
`comparator.json`, and `git diff --check` also succeed. The canonical
manuscript `paper/main.tex` builds with `latexmk` to `paper/main.pdf`; its log
contains no warning, undefined-reference,
undefined-citation, overfull, or underfull diagnostics.  This is not yet a
clean-clone or Comparator/NanoDa check, and the Lean 4.24 toolchain used in that assessment was
below the Palomar 4.28 minimum recorded then.

The earlier successful builds of Paper I and Paper II are historical checks.
Their sources and PDFs now live in `research/archive/manuscripts/`, outside
the active manuscript and release build requirements.

The 2026-10-27 SP113 working-tree assessment passes the full build (3273
jobs; only the two deliberate `Challenge.lean` warnings), the integrated
verification (1255 declaration checks, 565 examples, 1147 axiom reports),
and the new root-import finite-pushforward composition suite (ten examples,
ten enforced standard-three axiom audits). The existing finite norm/Chow,
localization, marked-cycle, supported-class and proof-dependency suites
also pass. All observed theorem axioms are within `propext`,
`Classical.choice` and `Quot.sound`. Active-library proof-gap scanning,
local links, notation-table widths and `git diff --check` pass. This
assessment preserves the pre-existing uncommitted work. It does not mark
the clean-clone, manuscript-rendering, submission or human-review release
sign-offs above complete.

The 2026-09-14 input-packaging checkpoint is recorded separately in
`working/0016-source-input-packages.md`. Full build (3028 jobs), integrated
verification without warnings, the 99-report standard-axiom allowlist audit,
explicit-premise/nonzero-boundary-defect regressions, unchanged submission
statements, source/parity review, and the single-PDF build and visual review
pass. No Comparator/NanoDa or clean-clone run is claimed. These worktree
checks do not complete the human or clean-clone release sign-offs above.

The 2026-11-05 working-tree migration uses Lean 4.35.0 and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The complete default build passes
3676 jobs, including the new finite-fiber cycle modules. All 52 current
research verification/diagnostic files pass in the isolated migration copy
and byte-match the applied sources; the integrated verification also passes
again from the actual repository path (1255 declaration checks, 565 examples,
1147 axiom reports). Observed theorem axioms stay within `propext`,
`Classical.choice` and `Quot.sound`; the production source scan is clear.
Lean 4.35 style/deprecation warnings and the two existing `Challenge.lean`
statement placeholders remain. Current documentation file/heading links,
exact dependency pins, Comparator JSON parsing and `git diff --check` pass.
The migration preserved the existing uncommitted work and retained a local
source/cache backup. General flat Chow pullback/descent and locally free
rank comparison remain open. No clean-clone, Comparator/NanoDa, manuscript
rendering, publication or human-review sign-off is added. See
[the migration record](working/0020-lean-4-35-migration.md).

The subsequent 2026-11-05 finite flat checkpoint closes the finite flat
Chow-descent and geometric-rank gaps left open by that migration. The
complete default build passes 4142 jobs. Seven selected standalone files
pass, including the integrated 1255-check/565-example/1147-axiom-report
inventory and the new rank/Chow suites with five examples and 32 enforced
standard-three axiom audits. The root-import Chow regression retains degree
two for a square-zero thickening. Finite-fiber, norm/Chow, pushforward
composition and localization regressions pass. Production proof-token
scanning, dependency pins, local file links and `git diff --check` pass;
the main README is 69 lines. General Betti/purity comparison and prescribed
Hodge-class generation remain open. These working-tree checks leave the
clean-clone and human-release boxes above unchanged. See
[the finite flat record](working/0021-finite-flat-chow-transfer.md).

The affine de Rham and modular-build checkpoint adds a constructed affine
complex, a bounded degree-zero algebra trace and finite split comparison.
The full build passes 4,172 jobs. The core, Chow and comparison entry points
also build independently; the core imports six project modules and excludes
project geometry, Chow and Betti. All five selected standalone suites pass,
including eight new examples and 37 enforced standard-three axiom audits.
The root inventory retains its 1,255 checks, 565 examples and 1,147 axiom
reports. Import-boundary checks, the production proof-token scan, dependency
pins, local file links and whitespace checks pass. The main README remains
69 lines. No Axiom Stacks package dependency is added; local proof adaptations
retain source attribution and licensing. General scheme trace and
positive-dimensional Betti comparison remain open. See
[the checkpoint](working/0022-affine-derham-trace-comparison.md) and
[focused build commands](BUILDING.md). Release sign-off boxes above retain
their previous status.

The polynomial/component extension passes the full 4,174-job build and the
root inventory with 1,264 checks, 565 examples and 1,156 axiom reports.
Seven new regression examples and 15 enforced axiom audits pass, as do the
existing comparison suite's 25 audits. The separate component target has
five project modules; the original core retains six. All 385 production
modules pass proof-token and external-Stacks-import scanning. Dependency
pins, import boundaries, local links and whitespace checks pass. See the
[implementation record](working/0023-polynomial-derham-components.md).
The Palomar preparation commands described in the
[handoff](working/PALOMAR_FIXED_RING_HANDOFF.md) are distinct from release
sign-off and independent Comparator/kernel replay.

The affine-line comparison checkpoint passes its 2,905-job focused build,
eight regressions and 23 enforced standard-three axiom audits. The existing
comparison suite retains its 25 passing audits. The full default build
passes 4,177 jobs; root verification passes 1,274 checks, 565 examples and
1,166 axiom reports. All 388 production modules pass proof-token scanning.
The new eight-module comparison target excludes project Chow/cycles and
boundary geometry, while the core/component targets retain their original
boundaries. Both indirect-negative import checks, pins, links and whitespace
checks pass. This is a degree-zero comparison for the complex affine line;
higher-degree and positive-codimension realization remain open. See the
[checkpoint](working/0024-affine-line-betti-comparison.md). No submission
candidate or release sign-off is finalized by these working-tree checks.

The graph-Chow checkpoint passes its 3,274-job focused build, 18 regressions
and 29 enforced standard-three axiom audits. The full default build passes
4,181 jobs; root verification passes 1,297 declaration checks, 568 examples
and 1,189 axiom reports. All reported axioms are within the standard three.
The 392 library modules plus the root pass proof-token and external-import
scanning. Six import boundaries, pins, local links and whitespace checks
pass; the focused graph-Chow closure has 151 project modules and excludes
project realization and collision geometry. See the
[checkpoint](working/0025-graph-chow-convolution.md) for the exact actual-Chow
scope and remaining prescribed-realization gap. README and module accounts
distinguish these results from the two fixed-ring Challenge statements;
historical/build exclusion is not treated as submission exclusion. Release
sign-offs and candidate selection remain unchanged.

The ordinary positive-degree checkpoint (2026-11-06) passes its combined
3,318-job focused build, 34 permanent examples and 48 enforced standard-three
axiom audits. The full default build passes 4,215 jobs; root verification
passes 1,334 declaration checks, 574 examples and 1,226 axiom reports, all
within the standard three (one report needs no axioms). All 421 library
modules plus the root pass proof-token/external-import scanning. Eight
import boundaries, three indirect-negative checks, pins, local links and
whitespace checks pass; the main README remains 69 lines. The actual
ordinary projective-line Chow-source cycle map lands in the constructed
and computed Čech–de Rham H². Scheme/singular/Hodge comparison and general
prescribed-class coverage remain open. See
[0026](working/0026-positive-degree-cycle-realization.md). Existing release
sign-offs, comparator selection and submission packaging remain unchanged.

The projective-line scheme checkpoint (2026-11-06) passes its 3,693-job
focused Make build, 38 permanent examples, a named logarithmic representative
regression and 58 enforced standard-three axiom audits, with no focused-suite
warnings. The full default build passes 4,578 jobs; root verification passes
1,350 declaration checks, 574 examples and 1,236 axiom reports within the
standard three (one report needs no axioms). All 460 library modules plus
the root pass proof-token/external-import scanning. Ten import boundaries,
three indirect-negative checks, pins, local documentation links and whitespace
checks pass. The main README remains 69 lines; existing warning scope remains.
The actual ordinary P¹ Chow map now lands in actual scheme de Rham H²,
through the proved sheaf/derived comparison. Singular/Betti realization,
generality and prescribed Hodge-class coverage remain open. See
[0027](working/0027-projective-line-scheme-comparison.md). Existing release
sign-offs, comparator selection and submission packaging remain unchanged.

The projective-line Betti-input checkpoint (2026-11-06) passes its 3,049-job
topology/cochain and 4,397-job analytic-period focused Make builds. Its three
suites pass 39 examples, five named calculations and 82 enforced
standard-three axiom audits, with zero suite warnings. The full default
build passes 4,976 jobs; root verification passes 1,368 declaration checks,
574 examples and 1,246 axiom reports within the standard three (one report
needs no axioms). The 466 library modules plus the root pass source scans;
twelve import boundaries, three indirect-negative checks, pins, local links
and whitespace checks pass. Existing warning scope remains; the main README
remains 69 lines. Actual P¹ complex topology, full rational singular
cochains and analytic scheme periods are constructed. Singular H²
computation, the oriented Betti comparison and general prescribed-class
coverage remain open. See [0028](working/0028-projective-line-betti-inputs.md).
Release sign-offs, comparator selection and submission packaging remain unchanged.

The rational small-chain checkpoint (2026-11-06) passes the 2,263-job pure
focused target and separate 2,949-job P¹ chart-topology regression build.
Its eleven suites pass 111 examples, 13 named calculations and 264 enforced
standard-three axiom audits with zero suite warnings. The full default
build passes 5,012 jobs; root verification passes 1,395 declaration checks,
574 examples and 1,263 axiom reports within the standard three (one report
needs no axioms). All 487 library modules plus the root pass source scans;
thirteen import boundaries, three indirect-negative checks, pins, local
links and whitespace checks pass. Existing warning scope remains; the main
README remains 69 lines. The actual native small-chain inclusion is now a
rational homology quasi-isomorphism for a genuine two-open cover. Full
singular cochain dualization, the P¹ H² calculation and oriented Betti
comparison remain open. See [0029](working/0029-small-singular-chains.md).
Release sign-offs, comparator selection and submission packaging remain unchanged.

The rational dualization/full singular Mayer–Vietoris checkpoint (2026-11-06)
passes its 2,489-job pure target and separate 2,949-job P¹ chart-topology
regression build. Four suites pass 40 examples, three named calculations
and 86 enforced standard-three axiom audits with zero suite warnings.
The full default build passes 5,018 jobs; root verification passes 1,411
declaration checks, 574 examples and 1,275 axiom reports within the standard
three (one report needs no axioms). All 493 library modules plus the root
pass source scans; fourteen import boundaries, three indirect-negative
checks, pins, local links and whitespace checks pass. Existing warning
scope remains; the main README remains 69 lines. The full rational singular
cover sequence and original continuous pullback formulas are constructed.
Circle/P¹ group calculations and oriented Betti comparison remain open.
The separate audit finds no completed general characteristic-zero
Hodge–de Rham degeneration proof, so no outside submission copy was made.
See [0031](working/0031-singular-cohomology-mayer-vietoris.md) and
[0030](working/0030-hodge-derham-degeneration-audit.md). Release sign-offs,
comparator selection and submission packaging remain unchanged.

The circle/projective-line singular cohomology checkpoint (2026-11-06)
passes its 2,689-job circle and 3,256-job actual P¹ focused builds. Six
suites pass 52 examples, 16 named mathematical checks and 165 enforced
standard-three axiom audits with zero suite warnings. The full default
build passes 5,068 jobs; root verification passes 1,512 declaration checks,
574 examples and 1,376 axiom reports within the standard three (one report
needs no axioms). All 505 library modules plus the root pass source scans;
seventeen import boundaries, three indirect-negative checks, pins, local
links and whitespace checks pass. Existing warning scope remains, including
92 root-verification style warnings; the main README remains 69 lines.
Actual circle H¹ and original P¹ singular H² are computed as rational
lines, with nonzero generators from original Mayer–Vietoris boundaries.
The standard oriented-loop/de Rham period comparison and ordinary Betti
cycle compatibility remain open. See
[0032](working/0032-circle-projective-line-singular-cohomology.md).
Release sign-offs, comparator selection and submission packaging remain unchanged.

The positive circle/P¹ boundary-period checkpoint (2026-11-07) passes its
2,694-job pure circle and 4,527-job complete period builds. Seven focused
suites pass 65 examples, seven named mathematical checks and 154 enforced
standard-three axiom audits with zero suite warnings. The full default
build passes 5,079 jobs; root verification passes 1,658 declaration checks,
574 examples and 1,522 axiom reports within the standard three (one report
needs no axioms). All 515 library modules plus the root pass source scans;
twenty-two import boundaries, three indirect-negative checks, pins, local
links and whitespace checks pass. Existing warning scope remains, including
92 root-verification style warnings; the main README remains 69 lines.
The actual positive circle pairing is +1. Actual analytic and singular
boundary periods uniquely fix a bounded equivalence to the genuine tensor
target; its raw Chern factor is `2πi` and its normalized square retains
the independently constructed ordinary Chow maps. General analytic/Gysin
identification and independent positive-degree Hodge filtration remain open.
See [0033](working/0033-oriented-boundary-period-comparison.md). Release
sign-offs, comparator selection and submission packaging remain unchanged.

The actual P¹ Hodge-filtration checkpoint (2026-11-07) passes its
3,159-job pure scheme and 4,537-job complete fixed-model builds, plus the
1,226-job native field-instance regression build. Four focused suites
pass 62 examples, ten named mathematical checks and 136 enforced
standard-three axiom audits with zero suite warnings. The full default
build passes 5,088 jobs; root verification passes 1,787 declaration checks,
574 examples and 1,651 axiom reports within the standard three (one report
needs no axioms). All 523 library modules plus the root pass source scans;
twenty-six import boundaries, four indirect-negative checks, pins, local
links and whitespace checks pass. Existing warning scope remains, including
92 root-verification style warnings; the main README remains 69 lines.
Actual derived inclusion images compute F¹H² = H² and F²H² = 0 for P¹
over every field. The bounded period comparison identifies the geometric
type (1,1), independently of cycle maps, and the fixed model has an explicit
infinity-class witness for every target class. General analytic/Gysin
identification and general characteristic-zero degeneration remain open.
See [0034](working/0034-projective-line-hodge-filtration.md). Release
sign-offs, comparator selection and submission packaging remain unchanged.

The actual P¹ zero-point Gysin checkpoint (2026-11-07) constructs
relative singular cochains, open-cover excision, the oriented local Thom
class and a map from the original support H⁰ to actual P¹ singular H².
Its unit is the positive cover generator and the ordinary cycle-class
image of the original scheme zero point; the integral and rational maps
factor through this geometric map and Chow degree. Five focused suites
pass 47 examples, 15 named checks and 181 enforced standard-three axiom
audits. The full build passes 5,099 jobs; the focused zero-point suite and
root inventory also pass against the later working tree. All 535 active
sources passed placeholder scans. Thirty-seven import boundaries, four
indirect-negative guards, dependency pins, local links and whitespace
checks passed.
Other points, chart independence and general Gysin remain open. See
[0035](working/0035-projective-line-zero-point-gysin.md). Release sign-offs
and submission packaging remain unchanged.

The finite harmonic and original-cover comparison checkpoint (2026-11-26)
passes the public-library build `lake build HodgeConjecture` (5,396 jobs)
and the complete root declaration inventory. The 1,858 printed axiom lists
stay within the standard three axioms. Both focused targets pass 43 axiom
audits, six controls and 124 import guards. The 730 active
library/root/solution sources have no proof-gap tokens; the two intentional
Challenge statement placeholders remain separate. The canonical 104-page
manuscript rebuilds without overfull boxes or undefined references, with
rendered review of the changed pages. This records cached working-tree
validation; clean-clone and human release sign-offs remain separate. See
[0059](working/0059-finite-cover-harmonic-comparison.md).

The exact finite-coverage aggregate checkpoint (2026-11-26) passes
`make check-finite-coverage`: ten arithmetic/geometric controls, fifteen
enforced standard-three axiom audits, 126 import guards, and executable
output `(true, false)`. The public-library build passes 5,399 jobs, and the
complete root inventory passes with 1,858 nonempty standard-three axiom
lists plus one axiom-free report. All 733 active library/root/Solution
sources pass proof-gap scanning; the two intentional Challenge placeholders
remain separate. Nonblocking Lean style/deprecation warnings remain.
The canonical 106-page manuscript builds without overfull boxes or undefined
references, with rendered review of the aggregate theorem, backend boundary
and declaration crosswalk. Local links and whitespace checks pass.
See [0060](working/0060-finite-coverage-certificate.md). This records cached
working-tree validation and leaves the clean-clone and human sign-offs above
unchanged.

The Galois coefficient-descent and harmonic-transport checkpoint (2026-11-26)
passes the new standalone verification's 17 controls and 35 enforced
standard-three axiom audits. The retained aggregate suite adds ten controls,
fifteen audits and runtime output `(true, false)`. All 130 import guards
pass. The public-library build passes 5,410 jobs and the complete root
inventory passes with 1,858 nonempty standard-three axiom lists plus one
axiom-free report. All 740 active library/root/Solution sources pass proof-gap
scanning; intentional Challenge placeholders remain separate. The three
copied source hashes and MIT notices are retained. The 107-page canonical
manuscript rebuilds without overfull boxes or undefined references, with
rendered review of the descent/transport section and declaration crosswalk.
Local links and whitespace checks pass; nonblocking wider-library style and
deprecation warnings remain. See [0061](working/0061-galois-harmonic-coverage.md).
This cached working-tree validation leaves clean-clone and human sign-offs
unchanged.

The actual geometric-cover checkpoint (2026-11-26) constructs the degree-two
finite étale cover from four reduced complex points to two, with original
ordinary Chow maps, native singular H⁰ comparison squares, and normalized
aggregate coverage of the whole independently computed two-dimensional Hodge
target. Positive-dimensional comparison and general generation remain open.
Validation on 2026-11-26: `make check-geometric-cover-coverage` passes
11 named normalization, fiber-coverage and degree controls, 40 enforced axiom
audits, and all 134 import guards. Every audited dependency is among
`propext`, `Classical.choice` and `Quot.sound`. The public-library build
`lake build HodgeConjecture` passes 5,415 jobs. The complete root inventory
passes with 1,858 nonempty standard-three axiom lists and 1 axiom-free report.
All 745 active library/root/Solution sources pass proof-gap scanning;
intentional Challenge statement placeholders remain separate. Local links,
dependency pins, unique manuscript labels and whitespace checks pass.
The canonical 109-page manuscript rebuilds without overfull boxes, undefined
references or LaTeX errors. Rendered pages 7–8 and 80–81 verify the new theorem,
concrete example and declaration crosswalk. Nonblocking wider-library Lean
style/deprecation warnings and one existing bibliography underfull-box notice
remain. This records cached working-tree validation; clean-clone and human
release sign-offs remain separate.
See [0062](working/0062-geometric-cover-coverage.md).

The positive-dimensional split projective-line cover checkpoint (2026-11-26)
constructs the actual fold `P¹ ⨿ P¹ ⟶ P¹`, native all-degree cochain transfer,
ordinary Chow decomposition and both original-map comparison squares in H².
The accepted aggregate retains the original full P¹ Hodge target. Connected
branched covers, general trace/Gysin naturality and general generation remain
open. No new Hodge-conjecture case is claimed.
Validation on 2026-11-26: `make check-p1-double-cover` passes 14
controls, 51 enforced standard-three axiom audits and all 139 import guards.
The controls include the two native component generators, failed diagonal
generation by one component, failed unnormalized binding, and a nonzero
anti-diagonal class killed by original Chow and native cohomological push.
The complete public-library build `lake build HodgeConjecture` passes
5,421 jobs. The root declaration inventory passes with 1,858 nonempty
standard-three axiom reports and 1 axiom-free report. All 751 active
library/root/Solution sources pass proof-gap scanning; intentional Challenge
statement placeholders remain separate. The pinned dependencies are unchanged.
Changed-document links, unique manuscript labels and whitespace checks pass.
The canonical 111-page manuscript rebuilds without overfull boxes,
undefined references or LaTeX errors. Its new proposition, construction and
declaration crosswalk pass rendered visual review. Nonblocking
Lean style/deprecation warnings and one existing bibliography underfull-box notice
remain. This is cached working-tree validation; clean-clone and human release
sign-offs remain separate.
See [0063](working/0063-projective-line-split-double-cover.md).

## Connected branched P¹ square-cover validation (2026-11-26)

Validation on 2026-11-26: `make check-p1-square-cover` passes 18
controls, 67 enforced standard-three axiom audits and all 146 import guards.
The controls retain the actual composite source grading and original maps,
separate singleton fibers from multiplicity two, compute the actual nilpotent
coordinate quotient, bind the native scheme map, reject an unnormalized
column and a degree-one transfer, and accept the unchanged full target.
All three realization exports pass serialized integration builds. The complete
public-library build `lake build HodgeConjecture` passes 5,430 jobs.
The root inventory passes 2,351 declaration checks and 574 examples, with
1,858 nonempty standard-three axiom reports and 1 axiom-free report.
All 759 active library/root/Solution sources pass proof-gap scanning;
intentional Challenge statement placeholders remain separate. Dependencies
and source pins are unchanged. Local document links, whitespace, 155 unique
manuscript labels and 178 resolved manuscript references pass inspection.
The canonical 112-page PDF rebuilds without overfull boxes, undefined
references or LaTeX errors. Pages 9–10 and 83–84 pass rendered visual review.
Only existing Lean style/deprecation notices and one bibliography underfull
notice remain. This is cached working-tree validation; clean-clone and human
release sign-offs remain separate.

The degree-specific trace is the singleton-supported point-Gysin construction;
general branched trace and arbitrary point-Gysin naturality remain open.
See [0064](working/0064-projective-line-square-cover.md).

## Actual local Thom/Gysin ramification validation (2026-11-26)

Validation on 2026-11-26: `make check-p1-ramification` passes 17 controls,
59 enforced standard-three axiom audits and all 150 import guards. The three
checked proof closures exclude all three earlier global-square H² results
and every declaration originating in the earlier square-cover aggregate,
including private/generated declarations. Final acceptance contains all five
required dependencies: the new local relative calculation, original relative
boundary naturality, actual chart/excision naturality, raw weighted zero-cycle
pullback and its original Chow quotient identity. These audit the current
formal proof route, rather than asserting minimal mathematical assumptions.
The controls reject the unweighted Gysin formula, reversed local orientation,
unnormalized target binding and a degree-one transfer, while retaining the
original model, full basis, actual maps, source grading and zero class.

All three realization exports pass serialized integration builds. The complete
public-library build `lake build HodgeConjecture` passes 5,435 jobs. The root
inventory passes 2,382 declaration checks and 574 examples, with 1,858 nonempty
standard-three axiom reports and 1 axiom-free report. All 764 active
library/root/Solution sources pass proof-gap scanning; intentional Challenge
statement placeholders remain separate. Dependencies and source pins are
unchanged. Local document links, whitespace, 157 unique manuscript labels
and 179 resolved references pass inspection. The canonical 114-page PDF
rebuilds without overfull boxes, undefined references or LaTeX errors.
Pages 10–12 and 84–86 pass rendered visual review. Only existing Lean
style/deprecation notices and one bibliography underfull notice remain.
This is cached working-tree validation; clean-clone and human release
sign-offs remain separate.

General point transport, coordinate independence, higher-codimension Gysin
and general proper/branched trace remain open. The reduced point square is
not claimed cartesian. See [0065](working/0065-projective-line-ramification-comparison.md).

## Finite-point Gysin and affine-coordinate validation (2026-11-27)

Validation on 2026-11-27: `make check-p1-finite-point-gysin` passes
21 controls, 68 enforced standard-three axiom audits and all 156 import guards.
The controls retain the same original model, full basis, source grading,
scheme sections and cycle maps; exercise negative and imaginary affine units;
reject a zero scale, reversed normalization, unnormalized column and degree-one
transfer; and recover the same original class at a nonzero finite center.
The two checked native Gysin project proof closures exclude all six old square/local
ramification module origins and every Chow/DeRham declaration. The checked
final family project closure excludes both earlier aggregate fixtures and all three
earlier global-square H² results, including private/generated declarations
from excluded origins. All seven required dependencies are present: actual
support-to-scheme binding, actual affine scheme-section evaluation, the compact
one-point extension, native affine homotopy, its original cohomology action,
the new geometric Gysin normalization and the original global finite-flat rank.
An additional visibility gate checks all 401 project private-body imports and
6,239 upstream metadata nodes, reading 442 additional exported headers
to include omitted private imports. It rejects every upstream edge back into
the project. Thus omitted upstream proof bodies cannot hide a project
dependency in these project closures.
These gates audit the current formal proof route, rather than minimal
mathematical assumptions.

All three realization exports pass serialized integration builds. The full
public-library build `lake build HodgeConjecture` passes 5,442 jobs. The root
inventory passes 2,416 declaration checks and 574 examples, with 1,858 nonempty
standard-three axiom reports and 1 axiom-free report. All 771 active
library/root/Solution sources pass proof-gap scanning; intentional Challenge
statement placeholders remain separate. Dependency and source pins are
unchanged. Changed-document links, whitespace, 159 unique manuscript labels
and 180 resolved references pass inspection. The canonical 116-page PDF
rebuilds without overfull boxes, undefined references or LaTeX errors.
Rendered pages 12–13 and 87–89 verify the proposition, proof, scope and
declaration crosswalk. Only existing wider-library Lean notices and one
bibliography underfull notice remain. This is cached working-tree validation;
clean-clone and human release sign-offs remain separate.


The certificate uses global square-cover rank two at the selected target
point; its push retains the earlier singleton-zero trace. Infinity Gysin,
nonlinear coordinates, finite-support additivity and general proper trace
remain open. See [0066](working/0066-projective-line-finite-point-gysin.md).

## Infinity Gysin and every-point validation (2026-11-27)

Validation on 2026-11-27: `make check-p1-infinity-gysin` passes
24 controls, 84 distinct enforced standard-three axiom audits and all 162 import
guards. Actual chart maps, support images, native singleton units and original
ordinary classes are retained. The controls compute actual circle H¹ minus and
reciprocal P¹ H² plus, reject omission of the cover-swap sign, exercise negative
and imaginary normal scales, reject a zero scale and reversed unit, and check
the complete point dichotomy. They retain the original full model, basis,
source grading and finite maps; reject unnormalized binding and degree one;
and recover the same original class, including the original infinity class.

Three checked native project proof closures exclude all six old square/local
ramification module origins and all Chow/DeRham declarations. The reciprocal
H² proof additionally excludes the entire absolute P¹ coordinate/generator
module. The checked final project closure excludes all three earlier aggregate
fixtures and all three earlier absolute-square H² results, including private
and generated declarations from excluded origins. All ten required actual
dependencies are present: reciprocal scheme-section evaluation, infinity's
support-to-scheme binding, original Mayer–Vietoris cover swap, native circle
inverse H¹, native reciprocal H², original infinity chart/excision pullback,
both finite and infinity Gysin units, the complete geometric point dichotomy
and original global finite-flat rank. The visibility gate checks all 408
project private-body imports and 6,239 upstream metadata nodes, reading
442 additional exported headers to include omitted private imports.
Missing bodies or any upstream return edge into the project fail the audit.
These gates audit the current formal proof route, rather than minimal
mathematical assumptions.

All three realization exports pass serialized integration builds. The full
public-library build `lake build HodgeConjecture` passes 5,449 jobs. The root
inventory passes 2,466 declaration checks and 574 examples, with 1,858 nonempty
standard-three axiom reports and 1 axiom-free report. All 778 active
library/root/Solution sources pass proof-gap scanning; intentional Challenge
statement placeholders remain separate. Dependency and source pins are
unchanged. Changed-document links and whitespace pass; the manuscript has
161 unique labels and 183 resolved references. The canonical
118-page PDF rebuilds without overfull boxes, undefined references or LaTeX
errors. The changed proposition, proof, scope and declaration crosswalk pass
rendered visual review. Only existing wider-library Lean notices and one
bibliography underfull notice remain. This is cached working-tree validation;
clean-clone and human release sign-offs remain separate.


This covers selected-chart point Gysin and original point-class certificates;
nonlinear overlap naturality, finite-support additivity and general proper
trace remain separate. See [0067](working/0067-projective-line-infinity-gysin.md).

## Finite-support Gysin validation (2026-11-27)

Validation on 2026-11-27: `make check-p1-finite-support-gysin` passes
28 controls, 100 distinct enforced standard-three axiom audits and all 168
import guards. Controls retain actual H⁰, literal singleton restrictions,
native delta classes, original support extensions and the canonical finite
assembly. Empty native source and target are zero. The zero/infinity balanced
class is nonzero in original supported H², has zero forgotten class, and
proves that forgetting is not injective. No supported injectivity argument
uses forgetting. The original weighted cycle, quotient map, full Hodge model,
basis, source grading and finite maps are retained. Empty support and
zero-total weighted classes fail the unit target-column condition; nonempty
unit averages and normalized original geometric pushforward recover the same
original average class. These are cycle-class statements, without asserting
that an arbitrary zero-total ordinary Chow class is zero.

Four checked native project proof closures and the final aggregate closure
pass their exclusion gates. Generic assembly excludes geometry, Gysin and
Chow/de Rham origins. Supported bijectivity and balanced nonzero proofs exclude
the absolute P¹ coordinate module and all three specified forget/absolute-Gysin
symbols, as well as old square and Chow/de Rham routes. The final endpoint
excludes all four older aggregate fixtures and three old absolute-square H²
results, including their private/generated declarations. All thirteen
required actual dependencies occur: original cochain gluing, relative sum-map
bijectivity, canonical finite assembly, original point restriction/evaluation,
actual point-chart Thom data, supported Gysin comparison, original raw cycle,
original rational quotient, unit mass and original global cover rank.
The visibility gate checks all 415 project private-body imports and
6,239 upstream metadata nodes, reading 442 additional exported headers
to include omitted private imports. Missing bodies and upstream return edges
into the project fail the audit. These gates describe the current formal proof
route, rather than minimal mathematical assumptions.

All three realization exports pass serialized integration builds. The full
public-library build `lake build HodgeConjecture` passes 5,456 jobs. The root
inventory passes 2,516 declaration checks and 574 examples, with 1,858 nonempty
standard-three axiom reports and 1 axiom-free report. All 785 active
library/root/Solution sources pass proof-gap scanning; intentional Challenge
statement placeholders remain separate. Dependency and source pins are
unchanged. Changed-document links and whitespace pass; the manuscript has
163 unique labels and 186 resolved references. The canonical
121-page PDF rebuilds without overfull boxes, undefined references or LaTeX
errors. Changed proposition, proof, scope and declaration-crosswalk pages pass
rendered visual review. Only existing wider-library Lean notices and one
bibliography underfull notice remain. This is cached working-tree validation;
clean-clone and human release sign-offs remain separate.


This proves finite-support additivity and the original weighted-cycle comparison;
nonlinear atlas naturality, higher codimension and general proper trace remain
separate. See [0068](working/0068-projective-line-finite-support-gysin.md).

## Actual supported square-fiber validation (2026-11-29)

Validation on 2026-11-29: `make check-p1-square-fiber` passes
36 concrete controls, 120 distinct enforced standard-three axiom audits and
all 175 import guards. Controls retain actual inverse-image supports,
original relative pullback/extension/finite assembly, singleton Thom
transport and the genuine deck permutation. Every regular coefficient is
one; branch coefficients are two. The concentrated (2,0) class has the
correct absolute total but fails actual supported deck invariance and
cannot be the actual supported square pullback. No claim that standalone
rank arithmetic rejects such an arbitrary cycle column is made.

Six native proof closures pass exclusion gates. Generic pullback/assembly
excludes geometry, cycles and local Gysin origins. Pre-total symmetry,
rigidity and the concentrated-class rejection exclude the four specified
degree-calculation origins, the three old absolute-square results and
actual geometric rank/fiber-degree symbols. Infinity's local calculation
excludes the old zero-ramification route and retains its own actual
reciprocal-chart, original cochain, excision and local Thom dependencies.
The independent scheme-length proof excludes Betti/de Rham origins and
retains positive local lengths and the original rank sum. The pointwise
native/scheme coefficient comparison has its own required-input audit.
The final full-target endpoint excludes all five earlier aggregate
fixtures and all three old absolute-square results, including private and
generated declarations. All 35 required dependency checks across these
closures pass, including the original raw/graded pullback, actual closed-point
equivalence, complete fiber reindexing, original inverse grading comparison
and ordinary rational quotient. These are checks of the current formal
proof route, rather than minimal mathematical assumptions.

The visibility gate checks all 424 project private-body imports and
6,240 upstream metadata nodes, reading
442 additional exported headers for omitted private imports.
Missing bodies and upstream return edges into the project fail the audit.
No heartbeat cap was raised to discharge the new mathematical proofs;
opaque equalities avoid unnecessary normalization of scheme/cycle data.

All three realization exports pass serialized integration builds. The full
public-library build passes 5,466 jobs. The root inventory passes
2,574 declaration checks and 574 examples, with
1,858 nonempty standard-three axiom reports and
1 axiom-free report. All 794 active library/root/Solution sources pass
proof-gap scanning; the intentional Challenge statement placeholders remain
separate. Dependency/source pins, changed-document links and whitespace pass.
The manuscript has 165 unique labels and 188 resolved references.
Its canonical 123-page PDF rebuilds without overfull boxes, undefined
references or LaTeX errors. The abstract, averaging remark, new proposition,
proof/scope and declaration crosswalk pass rendered visual review. Only
legacy wider-library Lean notices and one existing bibliography underfull
notice remain. This is cached working-tree validation; clean-clone and human
release sign-offs remain separate.

The supplied review remains pinned to November 27's published `1dd1b27`.
Its no-fresh-build qualification is preserved. The averaging projector and
balanced/uniform direct sum are now stated and proved as elementary
manuscript deductions, explicitly without separate named Lean declarations.
The actual weighted fiber certificate retains the same full Hodge model,
basis, source grading, finite maps and earlier zero-supported native push.
Normalized original pushforward recovers the same target point class.
General nonlinear atlas naturality, higher codimension, other varieties and
general proper/branched native trace remain open; no new Hodge-conjecture
case or cryptographic backend is claimed.

Canonical source SHA-256:
`90dce41c8cbdda167e3eed32dce865c69a40330ea7124b0448364b1d9b23b387`.
Canonical PDF SHA-256:
`4dacae0c292d8b5d4f147f65621f977e1129f57be90012c86bab811a887123d4`.

See [0069](working/0069-projective-line-square-fiber-pullback.md).
