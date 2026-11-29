# Actual supported square-fiber pullback (2026-11-29)

This extends [finite-support Gysin](0068-projective-line-finite-support-gysin.md)
to the original connected square cover of P¹. Every target point has its
actual full point-space fiber: a singleton at zero and infinity, and the two
distinct square roots elsewhere. Membership is proved equivalent to the
original scheme-induced continuous map equation.

`SingularSupportsPullback` constructs original relative precomposition for
actual inverse-image supports. Identity, composition, support extension,
forgetting, deck invariance and finite assembly naturality are proved for
these original maps. This generic leaf imports no geometry or Gysin.

`ProjectiveLineAffinePointTransport` proves that original affine pullback
preserves singleton Thom units. Its use of injective forgetting is restricted
to singleton supports, whose actual complement is contractible. It never
asserts that forgetting a two-point support is injective.

`ProjectiveLineSquareFiberPullback` uses the actual affine deck map z ↦ −z.
The original square is unchanged after this map, so original supported
pullback is invariant. Actual singleton pullback/extension naturality
permutes the two Thom summands. Native finite-support decomposition then
forces the two local coefficients to be equal. Only after this equality is
proved does the existing independently local-derived total degree two fix
each regular coefficient to one. A concentrated (2,0) class fails deck
invariance despite having the correct total absolute class.

`ProjectiveLineInfinityRamification` independently identifies the original
reciprocal scheme chart square with the actual complex square. The original
relative cochain diagram and actual chart/excision comparison carry local
Thom multiplication by two to infinity-supported H². No absolute P¹ degree
calculation determines this local map. Zero uses the preceding actual finite
chart local ramification theorem.

`ProjectiveLineSquareFiberGysin` attaches weight two to the actual source zero
and infinity and weight one to every other actual source point. Its native
H⁰ class on the actual fiber is defined by those point coefficients.
`supported_pullback_unit` identifies original supported pullback of every
target Thom unit with finite-support Gysin of this actual weighted class.
`supported_pullback` gives the linear formula for every singleton H⁰ class.
The weighted mass is always two, while the number of distinct fiber points
is one or two. Global rank and local multiplicity are kept separate.

`ProjectiveLineSquareFiberChow` independently indexes all actual source
scheme points in the original fiber. Actual residue-field degrees are one.
At a nonzero affine point, its distinct negated partner and the positive
local lengths in the original rank-two sum force local length one. Existing
scheme-theoretic branch lengths are two. Raw finite-fiber pullback is proved
to equal the original weighted sum of point supports; original composite
source grading and the original ordinary rational Chow quotient are retained.

`ProjectiveLineSquareFiberCycle` uses Mathlib's actual closed-point equivalence
for schemes locally of finite type over an algebraically closed field. It
identifies every native fiber point with every original scheme fiber point,
rather than merely showing inclusion of a chosen root list. Native supported
coefficients equal original scheme local lengths. Reindexing the original
raw, graded and Chow formulas retains the same points and weights.

`ProjectiveLineSquareFiberComparison` takes this actual weighted source
representative as its upstairs cycle. Original supported pullback supplies
the target column for the unchanged full Hodge model and basis. The actual
finite-flat Chow maps and original global rank two give an accepted
certificate at every target point. Normalized original pushforward recovers
the same target point class. The native push is still the earlier
zero-supported trace; this adds no general proper trace.

Generic nonlinear atlas-transition naturality, higher codimension, other
varieties and general proper/branched native trace remain open. This is a
bounded geometric comparison for the existing P¹ case, without a new
Hodge-conjecture case or a cryptographic backend.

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
