"""Keep standalone build layers independent of their downstream consumers."""

from collections import deque
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
RULES = {
    "HodgeConjecture.LinearAlgebra.Harmonic.Cohomology": (
        "HodgeConjecture.Boundary",
        "HodgeConjecture.Collision",
        "HodgeConjecture.Correspondence",
        "HodgeConjecture.Cycles",
        "HodgeConjecture.Geometry",
        "HodgeConjecture.Realization",
        "HodgeConjecture.Inputs",
        "HodgeConjecture.SheafCohomology",
    ),
    "HodgeConjecture.Correspondence.FilteredProjectorDefect": (
        "HodgeConjecture.Boundary",
        "HodgeConjecture.Collision",
        "HodgeConjecture.Cycles",
        "HodgeConjecture.Geometry",
        "HodgeConjecture.Realization",
        "HodgeConjecture.Inputs",
        "HodgeConjecture.SheafCohomology",
    ),
    "HodgeConjecture.Boundary.FilteredProjectorDefect": (
        "HodgeConjecture.Realization",
        "HodgeConjecture.Inputs.ChowLocalization",
    ),
    "HodgeConjecture.Realization.DeRham.Core": (
        "HodgeConjecture.Boundary",
        "HodgeConjecture.Collision",
        "HodgeConjecture.Correspondence",
        "HodgeConjecture.Cycles",
        "HodgeConjecture.Realization.Chow",
        "HodgeConjecture.Realization.Betti",
        "HodgeConjecture.Realization.DeRham.AffineGeometricDegree",
        "HodgeConjecture.Realization.DeRham.SplitComparison",
        "HodgeConjecture.Realization.DeRham.AffineLineComparison",
    ),
    "HodgeConjecture.Realization.Chow.FiniteFlatTransfer": (
        "HodgeConjecture.Realization.Betti",
        "HodgeConjecture.Realization.DeRham",
    ),
    "HodgeConjecture.Realization.Betti": (
        "HodgeConjecture.Realization.DeRham",
    ),
    "HodgeConjecture.Realization.Betti.ProjectiveLineProductClasses": (
        "HodgeConjecture.Realization.DeRham",
    ),
}
RULES["HodgeConjecture.Realization.DeRham.AffineComponents"] = RULES[
    "HodgeConjecture.Realization.DeRham.Core"
]
RULES["HodgeConjecture.Realization.DeRham.AffineLineComparison"] = (
    "HodgeConjecture.Boundary",
    "HodgeConjecture.Collision",
    "HodgeConjecture.Correspondence",
    "HodgeConjecture.Cycles",
    "HodgeConjecture.Realization.Chow",
    "HodgeConjecture.Realization.DeRham.AffineGeometricDegree",
    "HodgeConjecture.Realization.DeRham.SplitComparison",
)
RULES["HodgeConjecture.Correspondence.GraphChowBaseComparison"] = (
    "HodgeConjecture.Collision",
    "HodgeConjecture.Realization",
)
for mod in (
    "Correspondence.EndomorphismGraph",
    "Correspondence.GraphProjectionDegree",
    "Correspondence.FiniteProjectionDegree",
    "Correspondence.GenericFiberDegree",
    "Correspondence.GenericFiberPrincipal",
    "Correspondence.ProjectiveLineWeightedDegree",
    "Correspondence.QuadricGenericFiber",
    "Cycles.GenericFiberDimension",
    "Cycles.GenericFiberGeometry",
    "Cycles.GenericFiberStalk",
    "Cycles.ProductCurveProjection",
    "Cycles.ProjectiveLineResidueWeights",
    "Cycles.ProperCurveFinite",
    "Cycles.StalkIsoDivisor",
    "Geometry.ProductFiber",
    "Geometry.ProjectiveLineBaseChange",
):
    RULES[f"HodgeConjecture.{mod}"] = RULES[
        "HodgeConjecture.Correspondence.GraphChowBaseComparison"
    ]
RULES["HodgeConjecture.Realization.DeRham.PositiveDegree"] = (
    "HodgeConjecture.Boundary",
    "HodgeConjecture.Collision",
    "HodgeConjecture.Correspondence",
    "HodgeConjecture.Realization.Chow",
    "HodgeConjecture.Realization.Betti",
    "HodgeConjecture.Realization.DeRham.AffineGeometricDegree",
    "HodgeConjecture.Realization.DeRham.AffineLineComparison",
    "HodgeConjecture.Realization.DeRham.SplitComparison",
)
RULES["HodgeConjecture.Realization.DeRham.ProjectiveLineCycleClass"] = (
    "HodgeConjecture.Collision",
    "HodgeConjecture.Correspondence.GraphChowAlgebra",
    "HodgeConjecture.Correspondence.GraphChowBaseComparison",
    "HodgeConjecture.Realization.Chow",
    "HodgeConjecture.Realization.Betti",
    "HodgeConjecture.Realization.DeRham.AffineGeometricDegree",
    "HodgeConjecture.Realization.DeRham.AffineLineComparison",
    "HodgeConjecture.Realization.DeRham.SplitComparison",
)
RULES["HodgeConjecture.Realization.DeRham.ProjectiveLineSchemeComparison"] = (
    "HodgeConjecture.Cycles",
    "HodgeConjecture.Collision",
    "HodgeConjecture.Correspondence",
    "HodgeConjecture.Realization.Chow",
    "HodgeConjecture.Realization.Betti",
)
RULES["HodgeConjecture.Realization.DeRham.ProjectiveLineSchemeCycleClass"] = RULES[
    "HodgeConjecture.Realization.DeRham.ProjectiveLineCycleClass"
]
RULES["HodgeConjecture.Realization.Betti.SingularCochains"] = (
    "HodgeConjecture.Geometry",
    "HodgeConjecture.Cycles",
    "HodgeConjecture.Correspondence",
    "HodgeConjecture.Realization.Chow",
    "HodgeConjecture.Realization.DeRham",
    "HodgeConjecture.SheafCohomology",
)
RULES["HodgeConjecture.Realization.Betti.SimplicialCochains"] = RULES[
    "HodgeConjecture.Realization.Betti.SingularCochains"
] + (
    "HodgeConjecture.Realization.Betti.SingularDegreeZero",
    "HodgeConjecture.Realization.Betti.SingularCochains",
    "HodgeConjecture.Realization.Betti.SubcomplexCochains",
)
RULES["HodgeConjecture.Realization.Betti.SmallChains"] = RULES[
    "HodgeConjecture.Realization.Betti.SingularCochains"
]
for entry in (
    "HodgeConjecture.Realization.Betti.SubcomplexOperators",
    "HodgeConjecture.Realization.Betti.SingularSupportedChains",
    "HodgeConjecture.Realization.Betti.SingularSubdivisionIteration",
    "HodgeConjecture.Realization.Betti.CoverSingular",
    "HodgeConjecture.Realization.Betti.CoverSubdivisionSmallness",
    "HodgeConjecture.Realization.Betti.CoverSubdivisionHomotopy",
    "HodgeConjecture.Realization.Betti.CoverSmallChains",
    "HodgeConjecture.Realization.Betti.CoverSmallCochains",
):
    RULES[entry] = RULES["HodgeConjecture.Realization.Betti.SingularCochains"]
RULES["HodgeConjecture.Realization.Betti.SingularMayerVietorisMaps"] = RULES[
    "HodgeConjecture.Realization.Betti.SingularCochains"
]
RULES["HodgeConjecture.Realization.Betti.Examples.CircleCohomology"] = RULES[
    "HodgeConjecture.Realization.Betti.SingularCochains"
]
RULES["HodgeConjecture.Realization.Betti.Examples.ProjectiveLineSingularCohomology"] = (
    "HodgeConjecture.Correspondence",
    "HodgeConjecture.Realization.Chow",
    "HodgeConjecture.Realization.DeRham",
    "HodgeConjecture.SheafCohomology",
)
RULES["HodgeConjecture.Realization.Betti.ProjectiveLineCohomology"] = RULES[
    "HodgeConjecture.Realization.Betti.Examples.ProjectiveLineSingularCohomology"
]
RULES["HodgeConjecture.Realization.Betti.Examples.CircleOrientedPairing"] = RULES[
    "HodgeConjecture.Realization.Betti.SingularCochains"
]
for entry in (
    "HodgeConjecture.Realization.Betti.ProjectiveLineOrientation",
    "HodgeConjecture.Realization.Betti.ProjectiveLineComplexification",
):
    RULES[entry] = RULES[
        "HodgeConjecture.Realization.Betti.Examples.ProjectiveLineSingularCohomology"
    ]
RULES["HodgeConjecture.Realization.Betti.ProjectiveLineCycleClass"] = (
    "HodgeConjecture.Collision",
    "HodgeConjecture.Correspondence.GraphChowAlgebra",
    "HodgeConjecture.Correspondence.GraphChowBaseComparison",
    "HodgeConjecture.Realization.Chow",
    "HodgeConjecture.Realization.DeRham",
    "HodgeConjecture.SheafCohomology",
)
RULES["HodgeConjecture.Realization.DeRham.LaurentPeriods"] = (
    "HodgeConjecture.Geometry",
    "HodgeConjecture.Cycles",
    "HodgeConjecture.Correspondence",
    "HodgeConjecture.Realization.Chow",
    "HodgeConjecture.Realization.Betti",
    "HodgeConjecture.SheafCohomology",
)
RULES["HodgeConjecture.Realization.DeRham.LaurentOrientedArcs"] = RULES[
    "HodgeConjecture.Realization.DeRham.LaurentPeriods"
]
for entry in (
    "HodgeConjecture.Realization.DeRham.Core",
    "HodgeConjecture.Realization.DeRham.AffineComponents",
    "HodgeConjecture.Realization.DeRham.AffineLineComparison",
    "HodgeConjecture.Realization.DeRham.PositiveDegree",
    "HodgeConjecture.Realization.DeRham.ProjectiveLineCycleClass",
):
    RULES[entry] += ("HodgeConjecture.SheafCohomology",)

for entry in (
    "HodgeConjecture.Realization.DeRham.Core",
    "HodgeConjecture.Realization.DeRham.AffineComponents",
    "HodgeConjecture.Realization.DeRham.PositiveDegree",
    "HodgeConjecture.Realization.DeRham.ProjectiveLineCycleClass",
    "HodgeConjecture.Realization.DeRham.ProjectiveLineSchemeComparison",
    "HodgeConjecture.Realization.DeRham.ProjectiveLineSchemeCycleClass",
):
    RULES[entry] += (
        "HodgeConjecture.Realization.DeRham.LaurentPeriods",
        "HodgeConjecture.Realization.DeRham.ProjectiveLinePeriods",
    )

RULES["HodgeConjecture.Realization.DeRham.DegreeFiltration"] = (
    "HodgeConjecture.Geometry",
    "HodgeConjecture.Cycles",
    "HodgeConjecture.Boundary",
    "HodgeConjecture.Collision",
    "HodgeConjecture.Correspondence",
    "HodgeConjecture.SheafCohomology",
    "HodgeConjecture.Inputs",
    "HodgeConjecture.Realization.Betti",
    "HodgeConjecture.Realization.Chow",
    "HodgeConjecture.Realization.Transfer",
    "HodgeConjecture.Realization.FiberSum",
    "HodgeConjecture.Realization.HodgeClasses",
    "HodgeConjecture.Realization.HodgeTarget",
    "HodgeConjecture.Realization.DeRham.SheafComplex",
    "HodgeConjecture.Realization.DeRham.SheafHypercohomology",
    "HodgeConjecture.Realization.DeRham.TwoTermHypercohomology",
    "HodgeConjecture.Realization.DeRham.TwoTermDegreeFiltration",
    "HodgeConjecture.Realization.DeRham.HypercohomologyFiltration",
    "HodgeConjecture.Realization.DeRham.SchemeHodgeFiltration",
    "HodgeConjecture.Realization.DeRham.ProjectiveLineHodgeFiltration",
)
RULES["HodgeConjecture.Realization.DeRham.SchemeHodgeFiltration"] = (
    "HodgeConjecture.Geometry",
    "HodgeConjecture.Cycles",
    "HodgeConjecture.Realization.Betti",
    "HodgeConjecture.Realization.Chow",
    "HodgeConjecture.Correspondence",
    "HodgeConjecture.Collision",
)
RULES["HodgeConjecture.Realization.DeRham.ProjectiveLineHodgeFiltration"] = RULES[
    "HodgeConjecture.Realization.DeRham.ProjectiveLineSchemeComparison"
]
RULES["HodgeConjecture.Realization.Betti.ProjectiveLineHodgeStructure"] = RULES[
    "HodgeConjecture.Realization.Betti.Examples.ProjectiveLineSingularCohomology"
] + ("HodgeConjecture.Realization.Betti.ProjectiveLineCycleClass",)

RULES["HodgeConjecture.Realization.HodgeFiltration"] = (
    "HodgeConjecture.Geometry",
    "HodgeConjecture.Cycles",
    "HodgeConjecture.Boundary",
    "HodgeConjecture.Collision",
    "HodgeConjecture.Correspondence",
    "HodgeConjecture.SheafCohomology",
    "HodgeConjecture.Inputs",
    "HodgeConjecture.Realization.Betti",
    "HodgeConjecture.Realization.DeRham",
    "HodgeConjecture.Realization.Chow",
    "HodgeConjecture.Realization.HodgeClasses",
    "HodgeConjecture.Realization.HodgeTarget",
)
RULES["HodgeConjecture.Realization.FilteredHodgeTarget"] = tuple(
    forbidden for forbidden in RULES["HodgeConjecture.Realization.HodgeFiltration"]
    if forbidden != "HodgeConjecture.Realization.HodgeClasses"
)
RULES["HodgeConjecture.Realization.TateHodgeStructure"] = RULES[
    "HodgeConjecture.Realization.HodgeFiltration"
]
RULES["HodgeConjecture.Realization.HodgeTransport"] = RULES[
    "HodgeConjecture.Realization.HodgeFiltration"
]
for entry in (
    "HodgeConjecture.Geometry.ComplexPoints",
    "HodgeConjecture.Geometry.ComplexPointsFunctoriality",
    "HodgeConjecture.Geometry.AffineComplexPoints",
    "HodgeConjecture.Geometry.PolynomialComplexPoints",
    "HodgeConjecture.Geometry.EtaleAnalyticCoordinates",
    "HodgeConjecture.Geometry.SmoothComplexManifold",
    "HodgeConjecture.Geometry.LocallyContractible",
    "HodgeConjecture.Geometry.ProjectiveLineSmooth",
    "HodgeConjecture.Geometry.Holomorphic.SchemeEvaluation",
    "HodgeConjecture.Geometry.SectionAlgebra",
    "HodgeConjecture.Geometry.Holomorphic.FunctionAlgebra",
    "HodgeConjecture.Geometry.Holomorphic.Pullback",
    "HodgeConjecture.Geometry.Holomorphic.Wedge",
    "HodgeConjecture.Geometry.Holomorphic.Atlas",
    "HodgeConjecture.Geometry.Holomorphic.AtlasCoordinates",
    "HodgeConjecture.Geometry.Holomorphic.AtlasPoincare",
):
    RULES[entry] = (
        "HodgeConjecture.Cycles",
        "HodgeConjecture.Correspondence",
        "HodgeConjecture.Boundary",
        "HodgeConjecture.Collision",
        "HodgeConjecture.Inputs",
        "HodgeConjecture.Realization",
        "HodgeConjecture.SheafCohomology",
    )
RULES["HodgeConjecture.Realization.Betti.Scheme"] = (
    "HodgeConjecture.Cycles",
    "HodgeConjecture.Correspondence",
    "HodgeConjecture.Boundary",
    "HodgeConjecture.Collision",
    "HodgeConjecture.Inputs",
    "HodgeConjecture.Realization.Chow",
    "HodgeConjecture.Realization.DeRham",
    "HodgeConjecture.Realization.Betti.Examples",
)
for entry in (
    "HodgeConjecture.Realization.Betti.SingularPresheaf",
    "HodgeConjecture.Realization.Betti.SchemeSingularSheaves",
):
    RULES[entry] = RULES["HodgeConjecture.Realization.Betti.Scheme"]
for entry in (
    "HodgeConjecture.Realization.Betti.SingularLocallyZero",
    "HodgeConjecture.Realization.Betti.SingularLocalExactness",
    "HodgeConjecture.Realization.Betti.SingularSheafResolution",
    "HodgeConjecture.Realization.Betti.SingularSheafificationKernel",
    "HodgeConjecture.Realization.Betti.SingularCochainPatching",
    "HodgeConjecture.Realization.Betti.SingularSheafGlobalSections",
    "HodgeConjecture.Realization.Betti.SingularOpenRestriction",
    "HodgeConjecture.Realization.Betti.SingularSheafAcyclicity",
    "HodgeConjecture.Realization.Betti.SingularSheafHypercohomology",
    "HodgeConjecture.Realization.Betti.SingularConstantSheafCohomology",
):
    RULES[entry] = RULES["HodgeConjecture.Realization.Betti.Scheme"] + (
        "HodgeConjecture.Geometry",
    )
for entry in (
    "HodgeConjecture.Geometry.Holomorphic.Forms",
    "HodgeConjecture.Geometry.Holomorphic.LowDegree",
    "HodgeConjecture.Geometry.Holomorphic.Poincare",
    "HodgeConjecture.Geometry.Holomorphic.Dimension",
    "HodgeConjecture.Geometry.Holomorphic.Contraction",
    "HodgeConjecture.Geometry.Holomorphic.ParameterIntegral",
    "HodgeConjecture.Geometry.Holomorphic.RadialHomotopy",
    "HodgeConjecture.SheafCohomology.LocalExactness",
    "HodgeConjecture.Realization.DeRham.HolomorphicComplex",
    "HodgeConjecture.Realization.DeRham.HolomorphicPoincare",
):
    RULES[entry] = (
        "HodgeConjecture.Cycles",
        "HodgeConjecture.Correspondence",
        "HodgeConjecture.Boundary",
        "HodgeConjecture.Collision",
        "HodgeConjecture.Inputs",
        "HodgeConjecture.Realization.Betti",
        "HodgeConjecture.Realization.Chow",
        "HodgeConjecture.CommutativeAlgebra",
        "HodgeConjecture.Realization.DeRham.PresheafComplex",
    )
RULES["HodgeConjecture.Realization.DeRham.HolomorphicAtlasPoincare"] = RULES[
    "HodgeConjecture.Realization.DeRham.HolomorphicPoincare"
]
RULES["HodgeConjecture.Realization.DeRham.HolomorphicHypercohomology"] = RULES[
    "HodgeConjecture.Realization.DeRham.HolomorphicPoincare"
]
RULES["HodgeConjecture.LinearAlgebra.HomCoefficients"] = (
    "HodgeConjecture.Geometry",
    "HodgeConjecture.Realization",
    "HodgeConjecture.SheafCohomology",
    "HodgeConjecture.CommutativeAlgebra",
    "HodgeConjecture.Cycles",
    "HodgeConjecture.Correspondence",
    "HodgeConjecture.Boundary",
    "HodgeConjecture.Collision",
    "HodgeConjecture.Inputs",
)
RULES["HodgeConjecture.Realization.Betti.CoefficientChange"] = (
    "HodgeConjecture.Geometry",
    "HodgeConjecture.SheafCohomology",
    "HodgeConjecture.CommutativeAlgebra",
    "HodgeConjecture.Cycles",
    "HodgeConjecture.Correspondence",
    "HodgeConjecture.Boundary",
    "HodgeConjecture.Collision",
    "HodgeConjecture.Inputs",
    "HodgeConjecture.Realization.Chow",
    "HodgeConjecture.Realization.DeRham",
    "HodgeConjecture.Realization.Betti.Examples",
    "HodgeConjecture.Realization.Betti.ProjectiveLine",
)
RULES["HodgeConjecture.Realization.DeRham.AnalyticBettiComparison"] = (
    "HodgeConjecture.Cycles",
    "HodgeConjecture.Correspondence",
    "HodgeConjecture.Boundary",
    "HodgeConjecture.Collision",
    "HodgeConjecture.Inputs",
    "HodgeConjecture.CommutativeAlgebra",
    "HodgeConjecture.Realization.Chow",
    "HodgeConjecture.Realization.Betti.Examples",
    "HodgeConjecture.Realization.Betti.ProjectiveLine",
    "HodgeConjecture.Realization.DeRham.ProjectiveLine",
)
for entry in (
    "HodgeConjecture.SheafCohomology.ConstantLift",
    "HodgeConjecture.SheafCohomology.SheafifyKernel",
    "HodgeConjecture.SheafCohomology.SheafifyLocalLifts",
    "HodgeConjecture.SheafCohomology.SheafifyOpen",
    "HodgeConjecture.SheafCohomology.ComplexKernel",
    "HodgeConjecture.SheafCohomology.ComplexKernelComparison",
    "HodgeConjecture.SheafCohomology.DerivedPostcompose",
    "HodgeConjecture.SheafCohomology.FlasqueDerived",
    "HodgeConjecture.SheafCohomology.Hypercohomology",
    "HodgeConjecture.SheafCohomology.HypercohomologyComparison",
    "HodgeConjecture.SheafCohomology.ScalarRestriction",
    "HodgeConjecture.SheafCohomology.DerivedScalarRestriction",
    "HodgeConjecture.SheafCohomology.FlasqueComplex",
    "HodgeConjecture.SheafCohomology.FlasqueHypercohomology",
    "HodgeConjecture.SheafCohomology.LinearSheaves",
    "HodgeConjecture.SheafCohomology.AugmentedComplex",
):
    RULES[entry] = (
        "HodgeConjecture.Geometry",
        "HodgeConjecture.Realization",
        "HodgeConjecture.CommutativeAlgebra",
        "HodgeConjecture.Cycles",
        "HodgeConjecture.Correspondence",
        "HodgeConjecture.Boundary",
        "HodgeConjecture.Collision",
        "HodgeConjecture.Inputs",
    )
RULES["HodgeConjecture.Realization.DeRham.HolomorphicKaehler"] = tuple(
    forbidden for forbidden in RULES["HodgeConjecture.Realization.DeRham.HolomorphicComplex"]
    if forbidden not in (
        "HodgeConjecture.CommutativeAlgebra",
        "HodgeConjecture.Realization.DeRham.PresheafComplex",
    )
)
for entry in (
    "HodgeConjecture.Realization.DeRham.HolomorphicAtlasComplex",
    "HodgeConjecture.Realization.DeRham.HolomorphicFormsMap",
    "HodgeConjecture.Realization.DeRham.HolomorphicFormsNaturality",
    "HodgeConjecture.Realization.DeRham.HolomorphicFormsDifferential",
    "HodgeConjecture.Realization.DeRham.SchemeHolomorphicForms",
):
    RULES[entry] = RULES["HodgeConjecture.Realization.DeRham.HolomorphicKaehler"]
for entry in (
    "HodgeConjecture.Geometry.Holomorphic.Forms",
    "HodgeConjecture.Geometry.Holomorphic.LowDegree",
    "HodgeConjecture.Geometry.Holomorphic.Poincare",
    "HodgeConjecture.Geometry.Holomorphic.Dimension",
    "HodgeConjecture.Geometry.Holomorphic.Contraction",
    "HodgeConjecture.Geometry.Holomorphic.ParameterIntegral",
    "HodgeConjecture.Geometry.Holomorphic.RadialHomotopy",
):
    RULES[entry] += (
        "HodgeConjecture.Realization",
        "HodgeConjecture.SheafCohomology",
    )
RULES["HodgeConjecture.SheafCohomology.LocalExactness"] += (
    "HodgeConjecture.Geometry",
    "HodgeConjecture.Realization",
)
RULES["HodgeConjecture.Realization.Chow.FilteredTateGraphProjector"] = (
    "HodgeConjecture.Realization.Betti",
    "HodgeConjecture.Realization.DeRham",
    "HodgeConjecture.Inputs",
)
# The target can use the rational Chow quotient. Keep the independent
# filtration and statement free of proof strategies and modeled targets.
RULES["HodgeConjecture.Realization.GeometricHodgeStatement"] = (
    "HodgeConjecture.Realization.GeometricCycle",
    "HodgeConjecture.Realization.GeometricPeriodTests",
    "HodgeConjecture.Realization.GeometricHodgeCriteria",
    "HodgeConjecture.Realization.GeometricFilteredComparison",
    "HodgeConjecture.Realization.OrientedCycleClass",
    "HodgeConjecture.LinearAlgebra.PeriodDetection",
    "HodgeConjecture.Realization.GeometricHodgeBridge",
    "HodgeConjecture.Realization.CommonFixedTarget",
    "HodgeConjecture.Realization.RestrictedHodgeVariations",
    "HodgeConjecture.Realization.ToricFixedHodge",
    "HodgeConjecture.Realization.ToricVertexTransport",
    "HodgeConjecture.Realization.ToricAlternatingHodge",
    "HodgeConjecture.Realization.ToricReadingHodge",
    "HodgeConjecture.Realization.ToricGeometricStability",
    "HodgeConjecture.Realization.QuadricIncidenceComparison",
    "HodgeConjecture.Realization.QuadricGraphOperators",
    "HodgeConjecture.Realization.QuadricGraphDescent",
    "HodgeConjecture.Realization.Etale",
    "HodgeConjecture.Realization.QuadricExchangeGraph",
    "HodgeConjecture.Realization.Betti.QuadricRetraction",
    "HodgeConjecture.Correspondence.EndomorphismGraph",
    "HodgeConjecture.Correspondence.GraphProjectionDegree",
    "HodgeConjecture.Correspondence.QuadricGenericFiber",
    "HodgeConjecture.Realization.CycleOperators",
    "HodgeConjecture.Realization.Betti.QuadricAlgebraicActions",
    "HodgeConjecture.Realization.Betti.QuadricSampleCycles",
    "HodgeConjecture.Realization.Betti.QuadricPairReadings",
    "HodgeConjecture.Realization.Betti.QuadricAlternatingLift",
    "HodgeConjecture.Realization.Chow",
    "HodgeConjecture.Realization.HodgeClasses",
    "HodgeConjecture.Realization.HodgeTarget",
    "HodgeConjecture.Realization.Betti.Examples",
    "HodgeConjecture.Realization.Betti.ProjectiveLine",
    "HodgeConjecture.Geometry.DiagonalFixedLocus",
    "HodgeConjecture.Geometry.DiagonalToric",
    "HodgeConjecture.Inputs.ChowLocalization",
    "HodgeConjecture.Correspondence.GraphChow",
    "HodgeConjecture.Correspondence.GaloisCollision",
    "HodgeConjecture.Collision",
)

RULES["HodgeConjecture.Realization.DeRham.BettiHodgeTarget"] = (
    "HodgeConjecture.Cycles",
    "HodgeConjecture.Boundary",
    "HodgeConjecture.Collision",
    "HodgeConjecture.Correspondence",
    "HodgeConjecture.Inputs",
    "HodgeConjecture.Realization.Chow",
    "HodgeConjecture.Realization.Betti.Examples",
    "HodgeConjecture.Realization.Betti.ProjectiveLine",
    "HodgeConjecture.Realization.HodgeClasses",
    "HodgeConjecture.Realization.HodgeTarget",
)

for entry in (
    "HodgeConjecture.Realization.Betti.RelativeCochains",
    "HodgeConjecture.Realization.Betti.ShortExactQuasiIso",
    "HodgeConjecture.Realization.Betti.RelativeUnion",
    "HodgeConjecture.Realization.Betti.RelativeExcision",
    "HodgeConjecture.Realization.Betti.RelativeMayerVietoris",
    "HodgeConjecture.Realization.Betti.Examples.ComplexPointThom",
):
    RULES[entry] = RULES["HodgeConjecture.Realization.Betti.SingularCochains"]

for entry in (
    "HodgeConjecture.Realization.Betti.Examples.ProjectiveLinePointSupport",
    "HodgeConjecture.Realization.Betti.Examples.ProjectiveLineNormalChart",
    "HodgeConjecture.Realization.Betti.Examples.ProjectiveLineNormalChartBoundary",
):
    RULES[entry] = RULES["HodgeConjecture.Realization.Betti.ProjectiveLineCohomology"]

RULES["HodgeConjecture.Realization.Betti.ProjectiveLinePointGysin"] = RULES[
    "HodgeConjecture.Realization.Betti.ProjectiveLineCohomology"
] + (
    "HodgeConjecture.Realization.Betti.ProjectiveLineCycleClass",
    "HodgeConjecture.Realization.Betti.ProjectiveLineGysinCycleClass",
)
RULES["HodgeConjecture.Realization.Betti.ProjectiveLineGysinCycleClass"] = RULES[
    "HodgeConjecture.Realization.Betti.ProjectiveLineCycleClass"
]


RULES["HodgeConjecture.Realization.Betti.CircleCoverHarmonicComparison"] = RULES[
    "HodgeConjecture.Realization.Betti.SingularCochains"
]
RULES["HodgeConjecture.Realization.Betti.ProjectiveLineCoverHarmonicComparison"] = (
    "HodgeConjecture.Realization.DeRham",
)


RULES["HodgeConjecture.LinearAlgebra.ModularRankCertificate"] = (
    "HodgeConjecture.Boundary", "HodgeConjecture.Collision",
    "HodgeConjecture.Correspondence", "HodgeConjecture.Cycles",
    "HodgeConjecture.Geometry", "HodgeConjecture.Realization",
    "HodgeConjecture.Inputs", "HodgeConjecture.SheafCohomology",
)
RULES["HodgeConjecture.Realization.Chow.FiniteCoverageCertificate"] = (
    "HodgeConjecture.Realization.Betti", "HodgeConjecture.Realization.DeRham",
    "HodgeConjecture.Geometry", "HodgeConjecture.Cycles", "HodgeConjecture.Boundary",
)


RULES["HodgeConjecture.LinearAlgebra.GaloisDescent"] = RULES[
    "HodgeConjecture.LinearAlgebra.ModularRankCertificate"
]
RULES["HodgeConjecture.LinearAlgebra.GaloisGaussian"] = RULES[
    "HodgeConjecture.LinearAlgebra.GaloisDescent"
] + ("HodgeConjecture.LinearAlgebra.Harmonic",)
RULES["HodgeConjecture.LinearAlgebra.Harmonic.Transport"] = RULES[
    "HodgeConjecture.LinearAlgebra.Harmonic.Cohomology"
]
RULES["HodgeConjecture.Realization.Chow.GaloisHarmonicCoverage"] = RULES[
    "HodgeConjecture.Realization.Chow.FiniteCoverageCertificate"
]


RULES["HodgeConjecture.Correspondence.Examples.SplitFiniteCover"] = (
    "HodgeConjecture.Realization",
    "HodgeConjecture.Boundary", "HodgeConjecture.Geometry",
    "HodgeConjecture.Inputs", "HodgeConjecture.SheafCohomology",
)
RULES["HodgeConjecture.Realization.Chow.Examples.SplitOrdinaryChow"] = (
    "HodgeConjecture.Realization.Betti", "HodgeConjecture.Realization.DeRham",
)
RULES["HodgeConjecture.Realization.Chow.FiniteCoverCoverage"] = RULES[
    "HodgeConjecture.Realization.Chow.FiniteCoverageCertificate"
]
RULES["HodgeConjecture.Realization.Betti.Examples.SplitCoverTransfer"] = (
    "HodgeConjecture.Realization.DeRham", "HodgeConjecture.LinearAlgebra.Harmonic",
)


RULES["HodgeConjecture.Geometry.ComplexPointsCoproduct"] = RULES[
    "HodgeConjecture.Geometry.ComplexPointsFunctoriality"
]
RULES["HodgeConjecture.Geometry.SplitDoubleCover"] = (
    "HodgeConjecture.Realization", "HodgeConjecture.Cycles",
    "HodgeConjecture.Boundary", "HodgeConjecture.Collision",
    "HodgeConjecture.Correspondence", "HodgeConjecture.LinearAlgebra",
    "HodgeConjecture.Inputs", "HodgeConjecture.SheafCohomology",
)
RULES["HodgeConjecture.Realization.Betti.SingularDoubleCover"] = (
    "HodgeConjecture.Geometry", "HodgeConjecture.Cycles", "HodgeConjecture.Boundary",
    "HodgeConjecture.Collision", "HodgeConjecture.Correspondence",
    "HodgeConjecture.Realization.Chow", "HodgeConjecture.Realization.DeRham",
    "HodgeConjecture.Inputs", "HodgeConjecture.SheafCohomology",
    "HodgeConjecture.LinearAlgebra.Harmonic",
)
RULES["HodgeConjecture.Realization.Betti.SplitDoubleCover"] = (
    "HodgeConjecture.Cycles", "HodgeConjecture.Realization.Chow",
    "HodgeConjecture.Realization.DeRham", "HodgeConjecture.Boundary",
    "HodgeConjecture.Inputs", "HodgeConjecture.LinearAlgebra.Harmonic",
)
RULES["HodgeConjecture.Realization.Chow.SplitDoubleCover"] = (
    "HodgeConjecture.Realization.Betti", "HodgeConjecture.Realization.DeRham",
    "HodgeConjecture.LinearAlgebra.Harmonic",
)


RULES["HodgeConjecture.CommutativeAlgebra.PolynomialSquare"] = ()
RULES["HodgeConjecture.Geometry.ProjectiveLineSquare"] = (
    "HodgeConjecture.Realization", "HodgeConjecture.Boundary",
    "HodgeConjecture.Inputs", "HodgeConjecture.SheafCohomology",
)
RULES["HodgeConjecture.Realization.Betti.Examples.CircleSquare"] = RULES[
    "HodgeConjecture.Realization.Betti.SingularDoubleCover"
]
RULES["HodgeConjecture.Realization.Betti.SingularMayerVietorisNaturality"] = RULES[
    "HodgeConjecture.Realization.Betti.SingularDoubleCover"
]
RULES["HodgeConjecture.Realization.Betti.ProjectiveLineSquarePullback"] = (
    "HodgeConjecture.Realization.Chow", "HodgeConjecture.Realization.DeRham",
    "HodgeConjecture.LinearAlgebra.Harmonic", "HodgeConjecture.Inputs",
)
RULES["HodgeConjecture.Realization.Betti.ProjectiveLineSquareGysin"] = RULES[
    "HodgeConjecture.Realization.Betti.ProjectiveLineSquarePullback"
]
RULES["HodgeConjecture.Realization.Chow.ProjectiveLineSquare"] = RULES[
    "HodgeConjecture.Realization.Chow.SplitDoubleCover"
]


RULES["HodgeConjecture.Realization.Betti.RelativeCochainsNaturality"] = RULES[
    "HodgeConjecture.Realization.Betti.SingularDoubleCover"
]
RULES["HodgeConjecture.Realization.Betti.Examples.ComplexSquareThom"] = RULES[
    "HodgeConjecture.Realization.Betti.SingularDoubleCover"
]
RULES["HodgeConjecture.Realization.Betti.ProjectiveLineSquareRamification"] = RULES[
    "HodgeConjecture.Realization.Betti.ProjectiveLineSquarePullback"
]
RULES["HodgeConjecture.Realization.Chow.ProjectiveLineSquareRamification"] = RULES[
    "HodgeConjecture.Realization.Chow.SplitDoubleCover"
]


RULES["HodgeConjecture.Topology.OnePointHomotopy"] = ()
RULES["HodgeConjecture.Geometry.ProjectiveLineAffineChart"] = (
    "HodgeConjecture.Realization", "HodgeConjecture.Boundary",
    "HodgeConjecture.Inputs", "HodgeConjecture.SheafCohomology",
)
RULES["HodgeConjecture.Realization.Betti.Examples.ProjectiveLineAffine"] = (
    *RULES["HodgeConjecture.Realization.Betti.ProjectiveLineSquarePullback"],
    "HodgeConjecture.Geometry.ProjectiveLineSquare",
    "HodgeConjecture.Realization.Betti.ProjectiveLineSquarePullback",
    "HodgeConjecture.Realization.Betti.ProjectiveLineSquareGysin",
    "HodgeConjecture.Realization.Betti.ProjectiveLineSquareRamification",
    "HodgeConjecture.Realization.Betti.Examples.ComplexSquareThom",
    "HodgeConjecture.Realization.Betti.Examples.CircleSquare",
)
RULES["HodgeConjecture.Realization.Betti.Examples.ProjectiveLineFinitePointSupport"] = RULES[
    "HodgeConjecture.Realization.Betti.Examples.ProjectiveLineAffine"
]
RULES["HodgeConjecture.Realization.Betti.ProjectiveLineFinitePointGysin"] = RULES[
    "HodgeConjecture.Realization.Betti.Examples.ProjectiveLineAffine"
]
RULES["HodgeConjecture.Realization.Chow.ProjectiveLineFinitePoint"] = RULES[
    "HodgeConjecture.Realization.Chow.SplitDoubleCover"
]



RULES["HodgeConjecture.Geometry.ProjectiveLineInfinityChart"] = RULES[
    "HodgeConjecture.Geometry.ProjectiveLineAffineChart"
]
RULES["HodgeConjecture.Realization.Betti.SingularMayerVietorisSwap"] = RULES[
    "HodgeConjecture.Realization.Betti.SingularMayerVietorisNaturality"
]
RULES["HodgeConjecture.Realization.Betti.Examples.CircleInversion"] = (
    *RULES["HodgeConjecture.Realization.Betti.SingularDoubleCover"],
    "HodgeConjecture.Realization.Betti.Examples.CircleSquare",
    "HodgeConjecture.Realization.Betti.Examples.ComplexSquareThom",
)
RULES["HodgeConjecture.Realization.Betti.Examples.ProjectiveLineReciprocal"] = RULES[
    "HodgeConjecture.Realization.Betti.Examples.ProjectiveLineAffine"
]
RULES["HodgeConjecture.Realization.Betti.Examples.ProjectiveLineInfinitySupport"] = RULES[
    "HodgeConjecture.Realization.Betti.Examples.ProjectiveLineAffine"
]
RULES["HodgeConjecture.Realization.Betti.ProjectiveLineInfinityGysin"] = RULES[
    "HodgeConjecture.Realization.Betti.Examples.ProjectiveLineAffine"
]



for _finite_support_leaf in (
    "HodgeConjecture.Realization.Betti.SingularFiniteSupport",
    "HodgeConjecture.Realization.Betti.RelativeUnionSplit",
    "HodgeConjecture.Realization.Betti.RelativeAdditivity",
    "HodgeConjecture.Realization.Betti.SingularSupports",
):
    RULES[_finite_support_leaf] = RULES[
        "HodgeConjecture.Realization.Betti.SingularDoubleCover"
    ]
RULES["HodgeConjecture.Realization.Betti.ProjectiveLineSupportedPoint"] = RULES[
    "HodgeConjecture.Realization.Betti.Examples.ProjectiveLineAffine"
]
RULES["HodgeConjecture.Realization.Betti.ProjectiveLineFiniteSupportGysin"] = RULES[
    "HodgeConjecture.Realization.Betti.Examples.ProjectiveLineAffine"
]



# Supported pullback is defined before any point Gysin or scheme realization.
RULES["HodgeConjecture.Realization.Betti.SingularSupportsPullback"] = (
    *RULES["HodgeConjecture.Realization.Betti.SingularDoubleCover"],
    "HodgeConjecture.Realization.Betti.Examples.ComplexPointThom",
    "HodgeConjecture.Realization.Betti.Examples.ComplexSquareThom",
    "HodgeConjecture.Realization.Betti.ProjectiveLineSupportedPoint",
    "HodgeConjecture.Realization.Betti.ProjectiveLinePointGysin",
    "HodgeConjecture.Realization.Betti.ProjectiveLineFinitePointGysin",
    "HodgeConjecture.Realization.Betti.ProjectiveLineInfinityGysin",
    "HodgeConjecture.Realization.Betti.ProjectiveLineFiniteSupportGysin",
    "HodgeConjecture.Realization.Betti.ProjectiveLineSquareGysin",
    "HodgeConjecture.Realization.Betti.ProjectiveLineSquareFiberGysin",
    "HodgeConjecture.Realization.Betti.ProjectiveLineGysinCycleClass",
)
for _square_fiber_native_leaf in (
    "HodgeConjecture.Realization.Betti.Examples.ProjectiveLineSquareFiber",
    "HodgeConjecture.Realization.Betti.ProjectiveLineAffinePointTransport",
    "HodgeConjecture.Realization.Betti.ProjectiveLineSquareFiberPullback",
    "HodgeConjecture.Realization.Betti.ProjectiveLineInfinityRamification",
    "HodgeConjecture.Realization.Betti.ProjectiveLineSquareFiberGysin",
):
    RULES[_square_fiber_native_leaf] = RULES[
        "HodgeConjecture.Realization.Betti.ProjectiveLineSquarePullback"
    ]
RULES["HodgeConjecture.Realization.Chow.ProjectiveLineSquareFiber"] = RULES[
    "HodgeConjecture.Realization.Chow.SplitDoubleCover"
]


# The comparison imports both independently proved decompositions.
RULES["HodgeConjecture.Cycles.ClopenChow"] = (
    "HodgeConjecture.Realization", "HodgeConjecture.Collision", "HodgeConjecture.Inputs",
)
RULES["HodgeConjecture.Realization.Chow.Clopen"] = RULES[
    "HodgeConjecture.Realization.Chow.SplitDoubleCover"
]
RULES["HodgeConjecture.Realization.Betti.Clopen"] = RULES[
    "HodgeConjecture.Realization.Betti.SplitDoubleCover"
]
RULES["HodgeConjecture.Realization.ClopenCycleClass"] = (
    "HodgeConjecture.Collision", "HodgeConjecture.Inputs", "HodgeConjecture.Realization.DeRham",
)

RULES["HodgeConjecture.Realization.Betti.SupportedRestriction"] = RULES[
    "HodgeConjecture.Realization.Betti.Clopen"
]
for mod in (
    "OpenCycleClass", "ClopenNaturality", "ClopenReflection",
    "InvolutionCycleClass", "CycleOperators",
):
    RULES[f"HodgeConjecture.Realization.{mod}"] = RULES[
        "HodgeConjecture.Realization.ClopenCycleClass"
    ]
# The existing finite pushforward imports FixedInertia through its affine charts.
RULES["HodgeConjecture.Realization.DeRham.ProjectiveLineClopenNaturality"] = (
    "HodgeConjecture.Collision", "HodgeConjecture.Inputs.ChowLocalization",
    "HodgeConjecture.Inputs.FiniteEtaleExtension",
)

# The relative topology is independent of the algebraic cycle construction.
for mod in (
    "Residue", "SupportRemoval", "DisjointSupportDetection", "ComponentRestriction",
    "PieceResidue", "PuncturedNeighborhood", "WindingProduct", "PuncturedIndependence",
):
    RULES[f"HodgeConjecture.Realization.Betti.{mod}"] = RULES[
        "HodgeConjecture.Realization.Betti.SingularCochains"
    ]
for mod in (
    "AmbientCycleClass", "CycleResidues", "CycleIntersections", "LocalCycleClass",
    "WindingResidues", "TopDimensionalCycleClass", "ClopenSupported", "SupportedSpan",
):
    RULES[f"HodgeConjecture.Realization.{mod}"] = RULES[
        "HodgeConjecture.Realization.ClopenCycleClass"
    ]
for mod in ("ProjectiveLineSupported", "ProjectiveLineResidues"):
    RULES[f"HodgeConjecture.Realization.DeRham.{mod}"] = RULES[
        "HodgeConjecture.Realization.DeRham.ProjectiveLineClopenNaturality"
    ]

for mod in (
    "InvolutionSplitting", "ResidualTransport", "SpecializationCoverage",
    "CommonFixed", "RestrictedVariations", "ExchangeReadings",
):
    RULES[f"HodgeConjecture.LinearAlgebra.{mod}"] = RULES[
        "HodgeConjecture.LinearAlgebra.Harmonic.Cohomology"
    ]
RULES["HodgeConjecture.Realization.CommonFixedTarget"] = (
    "HodgeConjecture.Realization.GeometricHodgeBridge",
    "HodgeConjecture.Realization.Betti.QuadricCoverage",
    "HodgeConjecture.Realization.Chow.Examples",
    "HodgeConjecture.Realization.QuadricHodgeTarget",
    "HodgeConjecture.Realization.QuadricCommonFixed",
)
RULES["HodgeConjecture.Realization.Chow.ToricSignedCorrespondence"] = (
    "HodgeConjecture.Realization.GeometricHodgeStatement",
    "HodgeConjecture.Realization.Betti",
    "HodgeConjecture.Realization.DeRham",
)
for mod in (
    "ToricSignedExchange", "ToricAlternatingProjector", "ToricAlternatingLift",
    "ToricPairReading", "ToricReadingDescent", "ToricSignedSample",
    "ToricAlgebraicStability", "ToricSampleCycles", "ToricIncidenceFlip",
):
    RULES[f"HodgeConjecture.Realization.Chow.{mod}"] = RULES[
        "HodgeConjecture.Realization.Chow.ToricSignedCorrespondence"
    ]
# The glued line uses Cycles.FiniteTypeSchemeDimension. Its geometry
# must remain independent of the Chow quotient and of realizations.
for mod in ("DiagonalVertexCurveFinite", "ProjectiveLineProper"):
    RULES[f"HodgeConjecture.Geometry.{mod}"] = (
        "HodgeConjecture.Cycles.RationalChow",
        "HodgeConjecture.Cycles.ChowPushforward",
        "HodgeConjecture.Cycles.FiniteChowPushforward",
        "HodgeConjecture.Realization",
    )
RULES["HodgeConjecture.Realization.ToricVertexTransport"] = (
    "HodgeConjecture.Realization.Betti.QuadricRestricted",
    "HodgeConjecture.Realization.QuadricHodgeTarget",
)
RULES["HodgeConjecture.Realization.ToricReadingHodge"] = (
    "HodgeConjecture.Realization.Betti.QuadricPairReadings",
    "HodgeConjecture.Realization.Betti.QuadricRulingTransport",
    "HodgeConjecture.Realization.QuadricHodgeTarget",
)
RULES["HodgeConjecture.Realization.QuadricExchangeGraph"] = (
    "HodgeConjecture.Realization.DeRham",
    "HodgeConjecture.Realization.ToricGeometricStability",
)
for mod in ("QuadricIncidenceComparison", "QuadricGraphOperators", "QuadricGraphDescent"):
    RULES[f"HodgeConjecture.Realization.{mod}"] = (
        "HodgeConjecture.Realization.QuadricHodgeTarget",
        "HodgeConjecture.Realization.QuadricCommonFixed",
    )
RULES["HodgeConjecture.Realization.ToricGeometricStability"] = (
    "HodgeConjecture.Realization.Betti.QuadricRetraction",
    "HodgeConjecture.Realization.QuadricExchangeGraph",
    "HodgeConjecture.Realization.QuadricIncidenceComparison",
    "HodgeConjecture.Realization.QuadricGraphOperators",
    "HodgeConjecture.Realization.QuadricGraphDescent",
    "HodgeConjecture.Realization.Betti.QuadricAlgebraicActions",
    "HodgeConjecture.Realization.Betti.QuadricSampleCycles",
) + RULES["HodgeConjecture.Realization.ToricReadingHodge"]
RULES["HodgeConjecture.Realization.ToricAlternatingHodge"] = (
    "HodgeConjecture.Realization.Betti.QuadricAlternatingLift",
    "HodgeConjecture.Realization.Betti.QuadricRulingTransport",
    "HodgeConjecture.Realization.QuadricHodgeTarget",
)
RULES["HodgeConjecture.Realization.ToricFixedHodge"] = (
    "HodgeConjecture.Realization.Betti.QuadricRestricted",
    "HodgeConjecture.Realization.QuadricHodgeTarget",
)
RULES["HodgeConjecture.Realization.RestrictedHodgeVariations"] = (
    "HodgeConjecture.Realization.GeometricHodgeBridge",
    "HodgeConjecture.Realization.Betti.QuadricRestricted",
    "HodgeConjecture.Realization.QuadricCommonFixed",
)
RULES["HodgeConjecture.Geometry.QuadricFixedDiagonal"] = (
    "HodgeConjecture.Realization",
    "HodgeConjecture.Collision",
)
RULES["HodgeConjecture.Geometry.AffinePlaneContraction"] = (
    "HodgeConjecture.Realization", "HodgeConjecture.Cycles", "HodgeConjecture.Collision",
)
for mod in ("AffineSpaceBaseChange", "ComplexParameter", "ConjugateSlices"):
    RULES[f"HodgeConjecture.Geometry.{mod}"] = RULES["HodgeConjecture.Geometry.AffinePlaneContraction"]
# The étale calculations precede the comparisons with singular cohomology.
for mod in (
    "AdicLimit", "AdicGenerator", "BigCohomology", "PointVanishing",
    "OverSum", "SmallSite", "OverExtension", "BigSmall", "SmallRoots",
    "TowerComparison", "QuadricSmallSite",
    "AdicOrder", "AffineLifts", "FirstCohomology", "UnitDescent",
    "KummerUnits", "UnitsSheaf", "KummerCover", "KummerKernel",
    "KummerSequence", "KummerClass", "LineClutch", "LineBoundaryExact", "AffineUnitCocycle",
    "AffineUnitVanishing", "LineKummer", "QuadricKummer",
    "RootsSequence", "TowerBound", "QuadricPrime",
    "UnitDescentUFD", "AffineUnitUFD", "KummerObstruction", "RootSections",
    "PairCohomology", "LaurentUnits", "ProductCover", "AffineOverlaps",
    "AffineCohomology", "OverlapCohomology", "RelativeLineKernel", "QuadricCharts",
    "ChartExchange", "QuadricCollision", "PlaneObstruction", "SignedChart",
    "KummerRestriction", "KummerChart", "QuadricObstruction", "KummerChartTower",
    "IntegralChartKernel", "ChartDenominators", "RationalChartKernel",
    "ChartBaseChange", "CoefficientDescent", "QuadraticSign",
    "TorsionTower", "KummerLift", "TateObstruction", "DiagonalObstruction",
    "TwistedDiagonal", "TwistedQuotient", "SignedTower", "PlaneScaling", "SpaceDescent", "DerivedFieldPull",
    "BigSmallGenerator", "EtaleInverseImage", "SmallPullComparison", "ConstantPull",
    "ExtPullSquare", "BigSmallPull", "LocalRoot", "RootGerm",
    "RootCover", "SheafifySections", "RootPull", "DerivedExtPull",
    "SmallPullExact", "FieldPullExact",
    "BigSmallZero", "BigSmallBoundary", "KummerQuotient", "KummerBoundary", "KummerSign",
    "TateTower", "TateCohomology", "QuadricDiagonal", "QuadricTorsion",
    "QuadricReconstruction", "QuadricVanishingLine", "QuadricProjector",
):
    RULES[f"HodgeConjecture.Realization.Etale.{mod}"] = (
        "HodgeConjecture.Realization.Betti",
        "HodgeConjecture.Realization.DeRham",
        "HodgeConjecture.Realization.Etale.QuadricBettiComparison",
        "HodgeConjecture.Realization.Etale.QuadricScalarExtension",
        "HodgeConjecture.Realization.Etale.QuadricKummerComparison",
    )
RULES["HodgeConjecture.Realization.Betti.SingularAb"] = (
    "HodgeConjecture.Realization.Etale", "HodgeConjecture.Realization.DeRham",
    "HodgeConjecture.Cycles",
)
for mod in ("QuadricBettiComparison", "QuadricScalarExtension", "QuadricKummerComparison",
            "PlaneComparison", "PlaneInjection"):
    RULES[f"HodgeConjecture.Realization.Etale.{mod}"] = (
        "HodgeConjecture.Realization.DeRham",
        "HodgeConjecture.Realization.QuadricHodgeTarget",
    )
# Detection, local lifting and the general comparison have separate inputs.
RULES["HodgeConjecture.LinearAlgebra.PeriodDetection"] = ("HodgeConjecture.",)
RULES["HodgeConjecture.Realization.OrientedCycleClass"] = (
    "HodgeConjecture.Realization.GeometricHodge",
    "HodgeConjecture.Realization.GeometricPeriodTests",
    "HodgeConjecture.LinearAlgebra.PeriodDetection",
)
RULES["HodgeConjecture.Realization.DeRham.AnalyticCoefficientProjection"] = (
    "HodgeConjecture.Realization.GeometricHodge",
    "HodgeConjecture.Realization.OrientedCycleClass",
    "HodgeConjecture.Realization.GeometricCycle",
)
RULES["HodgeConjecture.Realization.GeometricHodgeCriteria"] = (
    "HodgeConjecture.Realization.ProjectiveLineOrientationTests",
    "HodgeConjecture.Realization.Betti.GeometricTests",
    "HodgeConjecture.Realization.QuadricHodgeTarget",
    "HodgeConjecture.Realization.Etale",
)
RULES["HodgeConjecture.LinearAlgebra.PadicQuadratic"] = (
    "HodgeConjecture.Realization", "HodgeConjecture.Geometry", "HodgeConjecture.Cycles",
)
# The common transition group uses both realizations, independently of Betti.
for mod in ("ProjectiveLineTransition", "ProjectiveLineTransitionDegree",
            "ProjectiveLineTransitionComparison", "ProjectiveLineTransitionScalars",
            "ProjectiveLineSignedExtension"):
    RULES[f"HodgeConjecture.Realization.{mod}"] = (
        "HodgeConjecture.Realization.Betti",
        "HodgeConjecture.Realization.QuadricHodgeTarget",
        "HodgeConjecture.Realization.GeometricHodgeStatement",
    )
RULES["HodgeConjecture.Geometry.QuadricRulings"] = (
    "HodgeConjecture.Boundary",
    "HodgeConjecture.Collision",
    "HodgeConjecture.Correspondence",
    "HodgeConjecture.Cycles",
    "HodgeConjecture.Realization",
)
for mod in (
    "QuadricDiagonal", "QuadricVanishingCycle", "QuadricRulingTransport", "QuadricResidualTransport",
    "SpecializationCoverage", "CommonFixed", "QuadricCoverage", "QuadricRestricted",
    "QuadricAlternatingLift", "QuadricPairReadings",
    "QuadricAlgebraicActions", "QuadricSampleCycles", "QuadricRetraction",
):
    RULES[f"HodgeConjecture.Realization.Betti.{mod}"] = RULES[
        "HodgeConjecture.Realization.Betti"
    ]


def without_comments(source):
    """Remove line comments and nested Lean block comments before reading imports."""
    result = []
    depth = 0
    index = 0
    while index < len(source):
        pair = source[index : index + 2]
        if pair == "/-":
            depth += 1
            index += 2
        elif depth and pair == "-/":
            depth -= 1
            result.append(" ")
            index += 2
        elif not depth and pair == "--":
            index = source.find("\n", index)
            if index == -1:
                break
        else:
            if not depth or source[index] == "\n":
                result.append(source[index])
            index += 1
    return "".join(result)


def project_imports(module):
    path = ROOT.joinpath(*module.split(".")).with_suffix(".lean")
    source = without_comments(path.read_text())
    imports = []
    for match in re.finditer(r"^(?:(?:public|private)\s+)?import\s+([^\n]+)", source, re.M):
        imports.extend(name for name in match[1].split() if name.startswith("HodgeConjecture"))
    return imports


def check_layers():
    failed = False
    for entry, forbidden in RULES.items():
        pending = deque([(entry, [entry])])
        seen = set()
        while pending:
            module, chain = pending.popleft()
            if module in seen:
                continue
            seen.add(module)
            # This extracted leaf only contains the original structure-map section algebras.
            # Scheme filtration may use it, while every analytic/concrete geometry module
            # remains forbidden. The leaf check below also prevents adding project inputs.
            shared_section_leaf = (
                entry == "HodgeConjecture.Realization.DeRham.SchemeHodgeFiltration"
                and module == "HodgeConjecture.Geometry.SectionAlgebra"
            )
            if not shared_section_leaf and any(
                module == prefix or module.startswith(prefix + ".") for prefix in forbidden
            ):
                print("FAIL import boundary: " + " -> ".join(chain), file=sys.stderr)
                failed = True
                continue
            pending.extend((name, chain + [name]) for name in project_imports(module))
        if entry in ("HodgeConjecture.Geometry.SectionAlgebra",
                     "HodgeConjecture.CommutativeAlgebra.PolynomialSquare",
                     "HodgeConjecture.Topology.OnePointHomotopy") and len(seen) != 1:
            print(f"FAIL {entry} must remain a project-independent leaf", file=sys.stderr)
            failed = True
        print(f"Checked {entry}: {len(seen)} project modules")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(check_layers())
