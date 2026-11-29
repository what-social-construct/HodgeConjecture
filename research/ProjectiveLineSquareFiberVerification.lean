module

public import HodgeConjecture.Realization.DeRham.ProjectiveLineSquareFiberComparison
public import HodgeConjecture.Realization.DeRham.ProjectiveLineSquareCoverage
public import HodgeConjecture.Realization.DeRham.ProjectiveLineRamificationComparison
public import HodgeConjecture.Realization.DeRham.ProjectiveLineFinitePointComparison
public import HodgeConjecture.Realization.DeRham.ProjectiveLinePointGysinComparison
public import HodgeConjecture.Realization.DeRham.ProjectiveLineFiniteSupportComparison
public import HodgeConjecture.MathlibCompat.DeclarationDependencies
public import Mathlib.Tactic.NormNum
public import Lean.Util.CollectAxioms
public import Lean.Util.Path

-- Refresh with: python3 scripts/update_finite_point_audit_imports.py --audit research/ProjectiveLineSquareFiberVerification.lean
-- BEGIN GENERATED PROJECT PRIVATE IMPORTS
import all HodgeConjecture.Boundary.Normalization.AffineEtaleAlgebra
import all HodgeConjecture.Boundary.Normalization.AffineNormality
import all HodgeConjecture.Boundary.Normalization.AffineNormalizationCoherence
import all HodgeConjecture.Boundary.Normalization.AffineNormalizationDiagram
import all HodgeConjecture.Boundary.Normalization.AffineNormalizationOpenImmersion
import all HodgeConjecture.Boundary.Normalization.AffineNormalizationRestriction
import all HodgeConjecture.Boundary.Normalization.ConjugateBoundary
import all HodgeConjecture.Boundary.Normalization.ConjugateNormalization
import all HodgeConjecture.Boundary.Normalization.DeckAction
import all HodgeConjecture.Boundary.Normalization.EtaleTensorSource
import all HodgeConjecture.Boundary.Normalization.FiniteAffineChart
import all HodgeConjecture.Boundary.Normalization.FiniteAffineCover
import all HodgeConjecture.Boundary.Normalization.FiniteEtaleGluedNormalClosure
import all HodgeConjecture.Boundary.Normalization.FiniteEtaleGluedRefinement
import all HodgeConjecture.Boundary.Normalization.FiniteEtaleNormalClosure
import all HodgeConjecture.Boundary.Normalization.FiniteEtaleNormalClosureRestriction
import all HodgeConjecture.Boundary.Normalization.FiniteFunctionField
import all HodgeConjecture.Boundary.Normalization.FiniteNormalClosure
import all HodgeConjecture.Boundary.Normalization.FixedRingLocalization
import all HodgeConjecture.Boundary.Normalization.FixedRingUnramified
import all HodgeConjecture.Boundary.Normalization.FullVisibleBoundary
import all HodgeConjecture.Boundary.Normalization.FunctionFieldNormalClosure
import all HodgeConjecture.Boundary.Normalization.GluedNormalClosureRefinement
import all HodgeConjecture.Boundary.Normalization.GluedNormalization
import all HodgeConjecture.Boundary.Normalization.GluedNormalizationChart
import all HodgeConjecture.Boundary.Normalization.GluedNormalizationProperties
import all HodgeConjecture.Boundary.Normalization.InertiaDiagram
import all HodgeConjecture.Boundary.Normalization.InvariantIntermediate
import all HodgeConjecture.Boundary.Normalization.Model
import all HodgeConjecture.Boundary.Normalization.NormalClosure
import all HodgeConjecture.Boundary.Normalization.NormalClosureConstruction
import all HodgeConjecture.Boundary.Normalization.NormalClosureFactor
import all HodgeConjecture.Boundary.Normalization.NormalClosureTensor
import all HodgeConjecture.Boundary.Normalization.NormalizationBaseChange
import all HodgeConjecture.Boundary.Normalization.NormalizationIntegralFactor
import all HodgeConjecture.Boundary.Normalization.NormalizationLocalization
import all HodgeConjecture.Boundary.Normalization.NormalizationTensor
import all HodgeConjecture.Boundary.Normalization.PrimeInertia
import all HodgeConjecture.Boundary.Normalization.SeparableFunctionField
import all HodgeConjecture.Boundary.Normalization.ValuationInertia
import all HodgeConjecture.Boundary.Normalization.VisibleRamification
import all HodgeConjecture.Boundary.Sheets.DecompositionSheets
import all HodgeConjecture.Boundary.Sheets.GaloisSheets
import all HodgeConjecture.Boundary.Sheets.InertiaQuotient
import all HodgeConjecture.CommutativeAlgebra.AtPrimeFractionField
import all HodgeConjecture.CommutativeAlgebra.DeRham.Complex
import all HodgeConjecture.CommutativeAlgebra.DeRham.Differential
import all HodgeConjecture.CommutativeAlgebra.FiniteFiberLength
import all HodgeConjecture.CommutativeAlgebra.FiniteLocalization
import all HodgeConjecture.CommutativeAlgebra.FiniteLocalizationFractionField
import all HodgeConjecture.CommutativeAlgebra.FiniteSemilocal
import all HodgeConjecture.CommutativeAlgebra.FiniteTensorProduct
import all HodgeConjecture.CommutativeAlgebra.FlatLocalLength
import all HodgeConjecture.CommutativeAlgebra.FlatLocalMultiplicity
import all HodgeConjecture.CommutativeAlgebra.GenericFiberAlgebra
import all HodgeConjecture.CommutativeAlgebra.IntegralIdealPolynomial
import all HodgeConjecture.CommutativeAlgebra.LatticeIndex
import all HodgeConjecture.CommutativeAlgebra.LocalLength
import all HodgeConjecture.CommutativeAlgebra.LocalizedPrincipalQuotient
import all HodgeConjecture.CommutativeAlgebra.LocalizedResidueDegree
import all HodgeConjecture.CommutativeAlgebra.MonicPrimeCoefficients
import all HodgeConjecture.CommutativeAlgebra.Multiplicity.FiniteSupport
import all HodgeConjecture.CommutativeAlgebra.Multiplicity.HomologicalComplexAbelian
import all HodgeConjecture.CommutativeAlgebra.Multiplicity.MinimalPrimeColength
import all HodgeConjecture.CommutativeAlgebra.Multiplicity.ModuleOrder
import all HodgeConjecture.CommutativeAlgebra.Multiplicity.Multiplication
import all HodgeConjecture.CommutativeAlgebra.Multiplicity.PeriodicAdditivity
import all HodgeConjecture.CommutativeAlgebra.Multiplicity.PeriodicDefs
import all HodgeConjecture.CommutativeAlgebra.Multiplicity.PeriodicLength
import all HodgeConjecture.CommutativeAlgebra.Multiplicity.PrimeFiltration
import all HodgeConjecture.CommutativeAlgebra.Multiplicity.RestrictedDivisors
import all HodgeConjecture.CommutativeAlgebra.Multiplicity.Support
import all HodgeConjecture.CommutativeAlgebra.Multiplicity.SupportLength
import all HodgeConjecture.CommutativeAlgebra.Multiplicity.TwoPeriodic
import all HodgeConjecture.CommutativeAlgebra.NormalGoingDown
import all HodgeConjecture.CommutativeAlgebra.PiTensorBaseChange
import all HodgeConjecture.CommutativeAlgebra.PolynomialSquare
import all HodgeConjecture.CommutativeAlgebra.PrimeQuotientCover
import all HodgeConjecture.CommutativeAlgebra.QuotientLengthBaseChange
import all HodgeConjecture.CommutativeAlgebra.ReducedArtinianFactor
import all HodgeConjecture.CommutativeAlgebra.ResidueLocalization
import all HodgeConjecture.CommutativeAlgebra.SemilocalLength
import all HodgeConjecture.CommutativeAlgebra.SeparabilityTrace
import all HodgeConjecture.CommutativeAlgebra.UnramifiedIntegralFactor
import all HodgeConjecture.Correspondence.Algebra
import all HodgeConjecture.Correspondence.Classes
import all HodgeConjecture.Correspondence.Etale
import all HodgeConjecture.Correspondence.EtaleClasses
import all HodgeConjecture.Correspondence.FiniteGroupProjector
import all HodgeConjecture.Correspondence.Graph
import all HodgeConjecture.Correspondence.Linearized
import all HodgeConjecture.Correspondence.ProjectorLift
import all HodgeConjecture.Correspondence.Scheme
import all HodgeConjecture.Cycles.AffineDimension
import all HodgeConjecture.Cycles.AffineDimensionFunction
import all HodgeConjecture.Cycles.AffinePrimeDimension
import all HodgeConjecture.Cycles.AffineResidueField
import all HodgeConjecture.Cycles.AffineResidueFieldDimension
import all HodgeConjecture.Cycles.AffineSchemeDimensionFunction
import all HodgeConjecture.Cycles.AffineSchemeResidueDegree
import all HodgeConjecture.Cycles.AffineSupportDimension
import all HodgeConjecture.Cycles.Basic
import all HodgeConjecture.Cycles.ChartResidueDegree
import all HodgeConjecture.Cycles.ChowPushforward
import all HodgeConjecture.Cycles.ClosedImmersionPushforward
import all HodgeConjecture.Cycles.CoefficientExtension
import all HodgeConjecture.Cycles.ComponentLocalLength
import all HodgeConjecture.Cycles.ComponentStalk
import all HodgeConjecture.Cycles.ConsecutivePrimeDimension
import all HodgeConjecture.Cycles.CycleDegree
import all HodgeConjecture.Cycles.DimensionFunction
import all HodgeConjecture.Cycles.DimensionFunctionRestriction
import all HodgeConjecture.Cycles.DivisorFiniteness
import all HodgeConjecture.Cycles.DivisorSupport
import all HodgeConjecture.Cycles.EquidimensionalDivisorPoint
import all HodgeConjecture.Cycles.FiberMultiplicityLocal
import all HodgeConjecture.Cycles.FiberResidueField
import all HodgeConjecture.Cycles.FiberStalkKernel
import all HodgeConjecture.Cycles.FieldDimensionFunction
import all HodgeConjecture.Cycles.FieldSupportDimension
import all HodgeConjecture.Cycles.FiniteAffineFiber
import all HodgeConjecture.Cycles.FiniteAffineLocalOrder
import all HodgeConjecture.Cycles.FiniteAffineResidue
import all HodgeConjecture.Cycles.FiniteAffineStalk
import all HodgeConjecture.Cycles.FiniteAffineStalkMap
import all HodgeConjecture.Cycles.FiniteChowPushforward
import all HodgeConjecture.Cycles.FiniteDivisorPoints
import all HodgeConjecture.Cycles.FiniteFiberClosedBaseChange
import all HodgeConjecture.Cycles.FiniteFiberDegree
import all HodgeConjecture.Cycles.FiniteFiberPullback
import all HodgeConjecture.Cycles.FiniteFlatChowDegree
import all HodgeConjecture.Cycles.FiniteFlatChowPullback
import all HodgeConjecture.Cycles.FiniteFlatComponentOrder
import all HodgeConjecture.Cycles.FiniteFlatLocalOrder
import all HodgeConjecture.Cycles.FiniteFlatPrincipalDivisor
import all HodgeConjecture.Cycles.FiniteFlatPrincipalRelations
import all HodgeConjecture.Cycles.FiniteFlatRank
import all HodgeConjecture.Cycles.FiniteGrading
import all HodgeConjecture.Cycles.FiniteLocalizationNorm
import all HodgeConjecture.Cycles.FinitePrincipalDivisor
import all HodgeConjecture.Cycles.FinitePrincipalDivisorImage
import all HodgeConjecture.Cycles.FinitePushforward
import all HodgeConjecture.Cycles.FinitePushforwardCoefficients
import all HodgeConjecture.Cycles.FinitePushforwardComposition
import all HodgeConjecture.Cycles.FinitePushforwardResidue
import all HodgeConjecture.Cycles.FinitePushforwardSquare
import all HodgeConjecture.Cycles.FiniteResidueField
import all HodgeConjecture.Cycles.FiniteSchemeLength
import all HodgeConjecture.Cycles.FiniteTypeDimension
import all HodgeConjecture.Cycles.FiniteTypeSchemeDimension
import all HodgeConjecture.Cycles.FlatComponentFunction
import all HodgeConjecture.Cycles.FlatComponents
import all HodgeConjecture.Cycles.FunctionFieldComparison
import all HodgeConjecture.Cycles.FunctionFieldMap
import all HodgeConjecture.Cycles.FunctionFieldNorm
import all HodgeConjecture.Cycles.FunctionFieldResidue
import all HodgeConjecture.Cycles.FunctionFieldTransport
import all HodgeConjecture.Cycles.GradedFinitePushforward
import all HodgeConjecture.Cycles.GradedPushforward
import all HodgeConjecture.Cycles.HeightOneFiniteness
import all HodgeConjecture.Cycles.IdealComap
import all HodgeConjecture.Cycles.IdealStalk
import all HodgeConjecture.Cycles.IntegralCodimension
import all HodgeConjecture.Cycles.IntegralDimension
import all HodgeConjecture.Cycles.IsomorphismTransport
import all HodgeConjecture.Cycles.LocalOrder
import all HodgeConjecture.Cycles.LocalOrderDeterminant
import all HodgeConjecture.Cycles.LocalOrderLocalization
import all HodgeConjecture.Cycles.LocalOrderNorm
import all HodgeConjecture.Cycles.LocalOrderNormFormula
import all HodgeConjecture.Cycles.LocalOrderTransport
import all HodgeConjecture.Cycles.LocalizationTranscendenceDegree
import all HodgeConjecture.Cycles.NormalizationDimension
import all HodgeConjecture.Cycles.NormalizationLocalDimension
import all HodgeConjecture.Cycles.OpenClosedLocalization
import all HodgeConjecture.Cycles.OpenGrading
import all HodgeConjecture.Cycles.OpenRestriction
import all HodgeConjecture.Cycles.OpenSupport
import all HodgeConjecture.Cycles.PointSupport
import all HodgeConjecture.Cycles.PolynomialMaximalHeight
import all HodgeConjecture.Cycles.PolynomialPrimeHeight
import all HodgeConjecture.Cycles.PrincipalDivisor
import all HodgeConjecture.Cycles.PrincipalDivisorDegree
import all HodgeConjecture.Cycles.PrincipalDivisorImage
import all HodgeConjecture.Cycles.PrincipalDivisorTransport
import all HodgeConjecture.Cycles.PrincipalRelations
import all HodgeConjecture.Cycles.ProjectiveLineChow
import all HodgeConjecture.Cycles.ProjectiveLineCycleDegree
import all HodgeConjecture.Cycles.ProjectiveLineDivisorPoints
import all HodgeConjecture.Cycles.ProjectiveLineFunctionField
import all HodgeConjecture.Cycles.ProjectiveLineGlobalOrder
import all HodgeConjecture.Cycles.ProjectiveLineInversionOrder
import all HodgeConjecture.Cycles.ProjectiveLineOrderDictionary
import all HodgeConjecture.Cycles.ProjectiveLinePrincipalDegree
import all HodgeConjecture.Cycles.ProjectiveLinePrincipalDegreeZero
import all HodgeConjecture.Cycles.PullbackStalk
import all HodgeConjecture.Cycles.RationalChow
import all HodgeConjecture.Cycles.RationalFiniteChowPushforward
import all HodgeConjecture.Cycles.RationalFunctionPresentation
import all HodgeConjecture.Cycles.ResidueDegree
import all HodgeConjecture.Cycles.ResidueNormalizationLift
import all HodgeConjecture.Cycles.ResidueNormalizationLocalization
import all HodgeConjecture.Cycles.ScalarExtensionQuotient
import all HodgeConjecture.Cycles.SchemeLocalOrder
import all HodgeConjecture.Cycles.StalkBaseChange
import all HodgeConjecture.Cycles.StructuralResidueField
import all HodgeConjecture.Cycles.SupportCodimension
import all HodgeConjecture.Cycles.SupportDimension
import all HodgeConjecture.Cycles.TopDegreeRelations
import all HodgeConjecture.Cycles.TranscendenceDegreeDrop
import all HodgeConjecture.Geometry.AffineComplexPoints
import all HodgeConjecture.Geometry.ComplexPoints
import all HodgeConjecture.Geometry.ComplexPointsFunctoriality
import all HodgeConjecture.Geometry.ProjectiveLine
import all HodgeConjecture.Geometry.ProjectiveLineAffineChart
import all HodgeConjecture.Geometry.ProjectiveLineInfinityChart
import all HodgeConjecture.Geometry.ProjectiveLineOpenCover
import all HodgeConjecture.Geometry.ProjectiveLinePoints
import all HodgeConjecture.Geometry.ProjectiveLineProduct
import all HodgeConjecture.Geometry.ProjectiveLineProductSections
import all HodgeConjecture.Geometry.ProjectiveLineProperties
import all HodgeConjecture.Geometry.ProjectiveLineSquare
import all HodgeConjecture.Geometry.SectionAlgebra
import all HodgeConjecture.Inputs.FixedInertia
import all HodgeConjecture.LinearAlgebra.Harmonic.CellComplex
import all HodgeConjecture.LinearAlgebra.Harmonic.Cellular
import all HodgeConjecture.LinearAlgebra.Harmonic.Cohomology
import all HodgeConjecture.LinearAlgebra.Harmonic.Equivalence
import all HodgeConjecture.LinearAlgebra.Harmonic.Hodge
import all HodgeConjecture.LinearAlgebra.HomCoefficients
import all HodgeConjecture.LinearAlgebra.ModularRankCertificate
import all HodgeConjecture.LinearAlgebra.UniversalIdempotentAlgebra
import all HodgeConjecture.MathlibCompat.Automorphism
import all HodgeConjecture.MathlibCompat.DeclarationDependencies
import all HodgeConjecture.MathlibCompat.Ramification
import all HodgeConjecture.Realization.Betti.AffineSimplexChains
import all HodgeConjecture.Realization.Betti.BarycentricMesh
import all HodgeConjecture.Realization.Betti.ChainHomologyClasses
import all HodgeConjecture.Realization.Betti.Circle
import all HodgeConjecture.Realization.Betti.CircleCoverHarmonicComparison
import all HodgeConjecture.Realization.Betti.CochainDualComparison
import all HodgeConjecture.Realization.Betti.CochainDualCoordinates
import all HodgeConjecture.Realization.Betti.CochainPair
import all HodgeConjecture.Realization.Betti.CoverSingular
import all HodgeConjecture.Realization.Betti.CoverSmallChains
import all HodgeConjecture.Realization.Betti.CoverSubdivisionHomotopy
import all HodgeConjecture.Realization.Betti.CoverSubdivisionSmallness
import all HodgeConjecture.Realization.Betti.Examples.AffineLineComplexPoints
import all HodgeConjecture.Realization.Betti.Examples.CircleCohomology
import all HodgeConjecture.Realization.Betti.Examples.CircleInversion
import all HodgeConjecture.Realization.Betti.Examples.CircleOrientedCycle
import all HodgeConjecture.Realization.Betti.Examples.CircleOrientedPairing
import all HodgeConjecture.Realization.Betti.Examples.CircleSquare
import all HodgeConjecture.Realization.Betti.Examples.CircleTopology
import all HodgeConjecture.Realization.Betti.Examples.ComplexPointThom
import all HodgeConjecture.Realization.Betti.Examples.ComplexSquareThom
import all HodgeConjecture.Realization.Betti.Examples.OnePointComplexInversion
import all HodgeConjecture.Realization.Betti.Examples.ProjectiveLineAffine
import all HodgeConjecture.Realization.Betti.Examples.ProjectiveLineAnalyticCover
import all HodgeConjecture.Realization.Betti.Examples.ProjectiveLineCanonicalPoints
import all HodgeConjecture.Realization.Betti.Examples.ProjectiveLineComplexPoints
import all HodgeConjecture.Realization.Betti.Examples.ProjectiveLineFinitePointSupport
import all HodgeConjecture.Realization.Betti.Examples.ProjectiveLineInfinitySupport
import all HodgeConjecture.Realization.Betti.Examples.ProjectiveLineNormalChart
import all HodgeConjecture.Realization.Betti.Examples.ProjectiveLineNormalChartBoundary
import all HodgeConjecture.Realization.Betti.Examples.ProjectiveLinePointSupport
import all HodgeConjecture.Realization.Betti.Examples.ProjectiveLineReciprocal
import all HodgeConjecture.Realization.Betti.Examples.ProjectiveLineSingularCohomology
import all HodgeConjecture.Realization.Betti.Examples.ProjectiveLineSquareFiber
import all HodgeConjecture.Realization.Betti.Examples.PuncturedComplexCircle
import all HodgeConjecture.Realization.Betti.NativeSimplexGeometry
import all HodgeConjecture.Realization.Betti.ProjectiveLineAffinePointTransport
import all HodgeConjecture.Realization.Betti.ProjectiveLineCohomology
import all HodgeConjecture.Realization.Betti.ProjectiveLineComplexification
import all HodgeConjecture.Realization.Betti.ProjectiveLineCoverHarmonicComparison
import all HodgeConjecture.Realization.Betti.ProjectiveLineCycleClass
import all HodgeConjecture.Realization.Betti.ProjectiveLineFinitePointGysin
import all HodgeConjecture.Realization.Betti.ProjectiveLineFiniteSupportGysin
import all HodgeConjecture.Realization.Betti.ProjectiveLineGysinCycleClass
import all HodgeConjecture.Realization.Betti.ProjectiveLineHodgeStructure
import all HodgeConjecture.Realization.Betti.ProjectiveLineInfinityGysin
import all HodgeConjecture.Realization.Betti.ProjectiveLineInfinityRamification
import all HodgeConjecture.Realization.Betti.ProjectiveLineOrientation
import all HodgeConjecture.Realization.Betti.ProjectiveLinePointGysin
import all HodgeConjecture.Realization.Betti.ProjectiveLineProductClasses
import all HodgeConjecture.Realization.Betti.ProjectiveLineSquareFiberGysin
import all HodgeConjecture.Realization.Betti.ProjectiveLineSquareFiberPullback
import all HodgeConjecture.Realization.Betti.ProjectiveLineSquareGysin
import all HodgeConjecture.Realization.Betti.ProjectiveLineSquarePullback
import all HodgeConjecture.Realization.Betti.ProjectiveLineSquareRamification
import all HodgeConjecture.Realization.Betti.ProjectiveLineSupportedPoint
import all HodgeConjecture.Realization.Betti.RationalDual
import all HodgeConjecture.Realization.Betti.RelativeAdditivity
import all HodgeConjecture.Realization.Betti.RelativeCochains
import all HodgeConjecture.Realization.Betti.RelativeCochainsNaturality
import all HodgeConjecture.Realization.Betti.RelativeExcision
import all HodgeConjecture.Realization.Betti.RelativeMayerVietoris
import all HodgeConjecture.Realization.Betti.RelativeUnion
import all HodgeConjecture.Realization.Betti.RelativeUnionSplit
import all HodgeConjecture.Realization.Betti.Scheme
import all HodgeConjecture.Realization.Betti.ShortExactQuasiIso
import all HodgeConjecture.Realization.Betti.SimplicialCochains
import all HodgeConjecture.Realization.Betti.SingularChainCoordinates
import all HodgeConjecture.Realization.Betti.SingularCochains
import all HodgeConjecture.Realization.Betti.SingularComponents
import all HodgeConjecture.Realization.Betti.SingularContractible
import all HodgeConjecture.Realization.Betti.SingularCyclePairing
import all HodgeConjecture.Realization.Betti.SingularDegreeZero
import all HodgeConjecture.Realization.Betti.SingularDegreeZeroNaturality
import all HodgeConjecture.Realization.Betti.SingularFiniteSupport
import all HodgeConjecture.Realization.Betti.SingularHomotopy
import all HodgeConjecture.Realization.Betti.SingularMayerVietoris
import all HodgeConjecture.Realization.Betti.SingularMayerVietorisMaps
import all HodgeConjecture.Realization.Betti.SingularMayerVietorisNaturality
import all HodgeConjecture.Realization.Betti.SingularMayerVietorisSwap
import all HodgeConjecture.Realization.Betti.SingularPathConnected
import all HodgeConjecture.Realization.Betti.SingularSubcomplexes
import all HodgeConjecture.Realization.Betti.SingularSubdivision
import all HodgeConjecture.Realization.Betti.SingularSubdivisionHomology
import all HodgeConjecture.Realization.Betti.SingularSubdivisionHomotopy
import all HodgeConjecture.Realization.Betti.SingularSubdivisionIteration
import all HodgeConjecture.Realization.Betti.SingularSubdivisionLocality
import all HodgeConjecture.Realization.Betti.SingularSubdivisionSmallness
import all HodgeConjecture.Realization.Betti.SingularSupportedChains
import all HodgeConjecture.Realization.Betti.SingularSupports
import all HodgeConjecture.Realization.Betti.SingularSupportsPullback
import all HodgeConjecture.Realization.Betti.SmallSingularComparison
import all HodgeConjecture.Realization.Betti.SmallSingularSubdivisionHomotopy
import all HodgeConjecture.Realization.Betti.SubcomplexChainCoordinates
import all HodgeConjecture.Realization.Betti.SubcomplexCochains
import all HodgeConjecture.Realization.Betti.SubcomplexConnectingRepresentative
import all HodgeConjecture.Realization.Betti.SubcomplexDegreeZeroRepresentative
import all HodgeConjecture.Realization.Betti.SubcomplexOperators
import all HodgeConjecture.Realization.Betti.SubdivisionGeometry
import all HodgeConjecture.Realization.Betti.TwoComponentBoundary
import all HodgeConjecture.Realization.Betti.VertexSubdivision
import all HodgeConjecture.Realization.Betti.VertexSubdivisionLocality
import all HodgeConjecture.Realization.Betti.VertexSubdivisionNaturality
import all HodgeConjecture.Realization.Chow.FiniteCoverCoverage
import all HodgeConjecture.Realization.Chow.FiniteCoverageCertificate
import all HodgeConjecture.Realization.Chow.HarmonicWitness
import all HodgeConjecture.Realization.Chow.Model
import all HodgeConjecture.Realization.Chow.ProjectiveLineFinitePoint
import all HodgeConjecture.Realization.Chow.ProjectiveLineSquare
import all HodgeConjecture.Realization.Chow.ProjectiveLineSquareFiber
import all HodgeConjecture.Realization.Chow.ProjectiveLineSquareRamification
import all HodgeConjecture.Realization.Chow.TransferProjector
import all HodgeConjecture.Realization.Chow.UpstairsGeneration
import all HodgeConjecture.Realization.DeRham.AffineCohomology
import all HodgeConjecture.Realization.DeRham.AffineDegreeZero
import all HodgeConjecture.Realization.DeRham.AffineFormsSheaf
import all HodgeConjecture.Realization.DeRham.AffineSectionCoordinates
import all HodgeConjecture.Realization.DeRham.AffineSheafAcyclicity
import all HodgeConjecture.Realization.DeRham.BettiHodgeTarget
import all HodgeConjecture.Realization.DeRham.DegreeFiltration
import all HodgeConjecture.Realization.DeRham.HypercohomologyFiltration
import all HodgeConjecture.Realization.DeRham.LaurentDifferentials
import all HodgeConjecture.Realization.DeRham.LaurentFormsSheaf
import all HodgeConjecture.Realization.DeRham.LaurentLogarithmicRegulator
import all HodgeConjecture.Realization.DeRham.LaurentOrientedArcs
import all HodgeConjecture.Realization.DeRham.LaurentPeriods
import all HodgeConjecture.Realization.DeRham.LaurentProjectiveCharts
import all HodgeConjecture.Realization.DeRham.LaurentResidue
import all HodgeConjecture.Realization.DeRham.Logarithmic
import all HodgeConjecture.Realization.DeRham.OpenImmersionForms
import all HodgeConjecture.Realization.DeRham.OpenImmersionTrivialization
import all HodgeConjecture.Realization.DeRham.PresheafComplex
import all HodgeConjecture.Realization.DeRham.ProjectiveLineCech
import all HodgeConjecture.Realization.DeRham.ProjectiveLineCechReduction
import all HodgeConjecture.Realization.DeRham.ProjectiveLineChern
import all HodgeConjecture.Realization.DeRham.ProjectiveLineCohomology
import all HodgeConjecture.Realization.DeRham.ProjectiveLineCoverageCertificate
import all HodgeConjecture.Realization.DeRham.ProjectiveLineCycleClass
import all HodgeConjecture.Realization.DeRham.ProjectiveLineFinitePointComparison
import all HodgeConjecture.Realization.DeRham.ProjectiveLineFiniteSupportComparison
import all HodgeConjecture.Realization.DeRham.ProjectiveLineFormsSheaf
import all HodgeConjecture.Realization.DeRham.ProjectiveLineHigherSheaves
import all HodgeConjecture.Realization.DeRham.ProjectiveLineHodgeComparison
import all HodgeConjecture.Realization.DeRham.ProjectiveLineHodgeCycleClass
import all HodgeConjecture.Realization.DeRham.ProjectiveLineHodgeFiltration
import all HodgeConjecture.Realization.DeRham.ProjectiveLinePeriodComparison
import all HodgeConjecture.Realization.DeRham.ProjectiveLinePeriods
import all HodgeConjecture.Realization.DeRham.ProjectiveLinePointGysinComparison
import all HodgeConjecture.Realization.DeRham.ProjectiveLineRamificationComparison
import all HodgeConjecture.Realization.DeRham.ProjectiveLineSchemeCharts
import all HodgeConjecture.Realization.DeRham.ProjectiveLineSchemeComparison
import all HodgeConjecture.Realization.DeRham.ProjectiveLineSchemeCycleClass
import all HodgeConjecture.Realization.DeRham.ProjectiveLineSheafAcyclicity
import all HodgeConjecture.Realization.DeRham.ProjectiveLineSheafCech
import all HodgeConjecture.Realization.DeRham.ProjectiveLineSquareCoverage
import all HodgeConjecture.Realization.DeRham.ProjectiveLineSquareFiberComparison
import all HodgeConjecture.Realization.DeRham.ProjectiveLineSquareFiberCycle
import all HodgeConjecture.Realization.DeRham.SchemeHodgeFiltration
import all HodgeConjecture.Realization.DeRham.SheafComplex
import all HodgeConjecture.Realization.DeRham.SheafHypercohomology
import all HodgeConjecture.Realization.DeRham.TwoTermDegreeFiltration
import all HodgeConjecture.Realization.DeRham.TwoTermHypercohomology
import all HodgeConjecture.Realization.FilteredHodgeTarget
import all HodgeConjecture.Realization.HodgeClasses
import all HodgeConjecture.Realization.HodgeFiltration
import all HodgeConjecture.Realization.Transfer
import all HodgeConjecture.SheafCohomology.AffineCoefficients
import all HodgeConjecture.SheafCohomology.AffineVanishing
import all HodgeConjecture.SheafCohomology.Basis
import all HodgeConjecture.SheafCohomology.BasisDegreeOne
import all HodgeConjecture.SheafCohomology.CechComplex
import all HodgeConjecture.SheafCohomology.DerivedPostcompose
import all HodgeConjecture.SheafCohomology.FlasqueCechVanishing
import all HodgeConjecture.SheafCohomology.FlasqueDerived
import all HodgeConjecture.SheafCohomology.Hypercohomology
import all HodgeConjecture.SheafCohomology.InjectiveRestriction
import all HodgeConjecture.SheafCohomology.LinearCoefficients
import all HodgeConjecture.SheafCohomology.LinearRestriction
import all HodgeConjecture.SheafCohomology.LinearSheaves
import all HodgeConjecture.SheafCohomology.LocalAffineCoefficients
import all HodgeConjecture.SheafCohomology.Locality
import all HodgeConjecture.SheafCohomology.OpenImmersionRestriction
import all HodgeConjecture.SheafCohomology.QuasicoherentBaseChange
import all HodgeConjecture.SheafCohomology.RingCechAcyclicity
import all HodgeConjecture.SheafCohomology.StandardCoverVanishing
import all HodgeConjecture.SheafCohomology.StandardOpenCover
import all HodgeConjecture.SheafCohomology.StructureModule
import all HodgeConjecture.SheafCohomology.TwoOpenModules
import all HodgeConjecture.Topology.OnePointHomotopy
-- END GENERATED PROJECT PRIVATE IMPORTS

@[expose] public section

/-! The actual square fibers retain original relative maps, independently
computed local coefficients and every original scheme preimage. The negative
(2,0) control has the right absolute total and the wrong supported symmetry.
Private-body visibility and recursive upstream metadata checks are retained.
No aggregate is accepted by importing any of the five older fixtures. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.ProjectiveLineSquareFiberVerification

open AlgebraicGeometry CategoryTheory HomologicalComplex Opposite Simplicial SchemeCycles
open ProjectiveLineComplexPoints ProjectiveLineSquareFiber ProjectiveLineBettiCohomology
open ProjectiveLineSquareFiberComparison
open scoped BigOperators

local instance : DecidableEq Point := Classical.decEq Point

theorem unchanged_full_model_basis_source_and_original_maps :
    model = ProjectiveLineCoverageCertificate.model ∧
    basis = ProjectiveLineCoverageCertificate.basis ∧
    CoverChow = RationalChowGroup
      (DimensionFunction.ofLocallyOfFiniteType ℂ (projectiveLine ℂ)
        (cover ≫ (projectiveLine ℂ ↘ Spec (.of ℂ)))) 0 ∧
    actualPull = rationalChowFiniteFlatPullback ℂ
      (projectiveLine ℂ ↘ Spec (.of ℂ)) cover 0 ∧
    actualPush = rationalChowFinitePushforward ℂ
      (projectiveLine ℂ ↘ Spec (.of ℂ)) cover 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem actual_pair_pullback_evaluates_original_cochains
    (f : SingularSupports.space Point ⟶ SingularSupports.space Point)
    (F G : Set Point) (h : f ⁻¹' G ⊆ F) (n : ℕ)
    (φ : RelativeCochains.Cochain (SingularSupports.boundary Point G) n)
    (σ : (SingularSupports.singular Point).obj (op ⦋n⦌)) :
    SingularSupportsPullback.pullbackComplex f (F := F) (G := G) h =
      RelativeCochains.pullback (TopCat.toSSet.map f) (SingularSupportsPullback.pairCondition f h) ∧
    ((SingularSupportsPullback.pullbackComplex f h).f n φ).val σ =
      φ.val ((TopCat.toSSet.map f).app (op ⦋n⦌) σ) :=
  ⟨rfl, SingularSupportsPullback.pullbackComplex_val f h n φ σ⟩

theorem original_supported_pullback_is_identity_and_composable
    (f g : SingularSupports.space Point ⟶ SingularSupports.space Point)
    (F G K : Set Point) (hf : f ⁻¹' G ⊆ F) (hg : g ⁻¹' K ⊆ G) (n : ℕ) :
    SingularSupportsPullback.pullback (𝟙 (SingularSupports.space Point))
      (Set.Subset.rfl : (𝟙 (SingularSupports.space Point)) ⁻¹' F ⊆ F) n = LinearMap.id ∧
    SingularSupportsPullback.pullback (f ≫ g) (F := F) (G := K)
      (SingularSupportsPullback.compCondition hf hg) n =
      (SingularSupportsPullback.pullback f hf n).comp
        (SingularSupportsPullback.pullback g hg n) :=
  ⟨SingularSupportsPullback.pullback_id F n,
    SingularSupportsPullback.pullback_comp f g hf hg n⟩

theorem actual_pullback_commutes_with_original_forgetting
    (f : SingularSupports.space Point ⟶ SingularSupports.space Point)
    (F G : Set Point) (h : f ⁻¹' G ⊆ F) (n : ℕ) :
    (SingularSupports.forget Point F n).comp
        (SingularSupportsPullback.pullback f (F := F) (G := G) h n) =
      (SingularCochains.cohomologyPullback f n).hom.comp (SingularSupports.forget Point G n) :=
  SingularSupportsPullback.pullback_forget f h n

theorem finite_assembly_naturality_uses_actual_fiber_pullbacks
    (f : SingularSupports.space Point ⟶ SingularSupports.space Point)
    (S : Finset Point) (F : Set Point) (h : f ⁻¹' (S : Set Point) ⊆ F) (n : ℕ) :
    (SingularSupportsPullback.pullback f (F := F) (G := (S : Set Point)) h n).comp
      (SingularSupports.assemble Point S n) =
        SingularSupportsPullback.fiberAssembly f S F h n :=
  SingularSupportsPullback.pullback_assemble_map f S F h n

theorem actual_fiber_is_the_full_original_point_preimage (x p : Point) :
    x ∈ fiber p ↔ pointMap x = p := mem_fiber_iff x p

theorem branch_supports_are_singletons_and_regular_supports_have_two_points
    (a : ℂ) (ha : a ≠ 0) :
    fiber (finite 0) = {finite 0} ∧ fiber infinity = {infinity} ∧
    (fiber (finite 0)).card = 1 ∧ (fiber infinity).card = 1 ∧
    (fiber (finite a)).card = 2 :=
  ⟨fiber_zero, fiber_infinity, fiber_card_zero, fiber_card_infinity, fiber_card_finite ha⟩

theorem original_affine_deck_map_lies_over_the_actual_square (z : ℂ) :
    deckMap (finite z) = finite (-z) ∧ deckMap infinity = infinity ∧
    deckMap ≫ pointMap = pointMap :=
  ⟨deckMap_finite z, deckMap_infinity, deck_square⟩

theorem original_deck_permutation_exchanges_the_actual_roots (a : ℂ) :
    deckPermutation (finite a) (ProjectiveLineSquareFiberPullback.positiveRoot a) =
      ProjectiveLineSquareFiberPullback.negativeRoot a ∧
    Function.Involutive (deckPermutation (finite a)) :=
  ⟨ProjectiveLineSquareFiberPullback.deck_positiveRoot a,
    ProjectiveLineSquareFiberPullback.deckPermutation_involutive (finite a)⟩

theorem singleton_affine_pullback_transports_actual_thom_units
    (a : ℂ) (u : ℂˣ) (x y : Point) (hxy : ProjectiveLineAffine.affineMap a u x = y) :
    ProjectiveLineAffinePointTransport.singletonPullOfImage a u x y hxy 2
      (ProjectiveLineAffinePointTransport.unitThom y) =
        ProjectiveLineAffinePointTransport.unitThom x ∧
    Function.Bijective (ProjectiveLineSupportedPoint.forget x) :=
  ⟨ProjectiveLineAffinePointTransport.singletonPullOfImage_unit a u x y hxy,
    ProjectiveLineAffinePointTransport.forget_bijective x⟩

theorem actual_supported_pullback_is_deck_invariant (p : Point) :
    ProjectiveLineSquareFiberPullback.deckPull p 2
      (ProjectiveLineSquareFiberPullback.pulledThom p) =
        ProjectiveLineSquareFiberPullback.pulledThom p :=
  ProjectiveLineSquareFiberPullback.pulledThom_deck_invariant p

theorem original_deck_action_commutes_with_finite_supported_gysin
    (p : Point) (z : SingularFiniteSupport.H0 (fiber p)) :
    ProjectiveLineSquareFiberPullback.deckPull p 2
      (ProjectiveLineFiniteSupportGysin.supportedGysin (fiber p) z) =
    ProjectiveLineFiniteSupportGysin.supportedGysin (fiber p)
      (ProjectiveLineSquareFiberPullback.deckH0Pull p z) :=
  ProjectiveLineSquareFiberPullback.deck_supportedGysin p z

theorem supported_symmetry_forces_equal_coefficients_before_total_degree
    (a : ℂ) (z : ProjectiveLineSquareFiberPullback.SupportedFiber (finite a) 2)
    (hz : ProjectiveLineSquareFiberPullback.deckPull (finite a) 2 z = z) :
    ProjectiveLineSquareFiberPullback.localWeights (finite a) z
        (ProjectiveLineSquareFiberPullback.positiveRoot a) =
      ProjectiveLineSquareFiberPullback.localWeights (finite a) z
        (ProjectiveLineSquareFiberPullback.negativeRoot a) :=
  ProjectiveLineSquareFiberPullback.unramified_weights_equal a z hz

theorem symmetry_and_independent_total_determine_regular_coefficients
    (a : ℂ) (ha : a ≠ 0)
    (z : ProjectiveLineSquareFiberPullback.SupportedFiber (finite a) 2)
    (hz : ProjectiveLineSquareFiberPullback.deckPull (finite a) 2 z = z)
    (htotal : SingularSupports.forget Point (fiber (finite a) : Set Point) 2 z =
      (2 : ℚ) • coverGenerator) :
    z = ProjectiveLineFiniteSupportGysin.supportedGysin (fiber (finite a))
      (SingularDegreeZeroNaturality.constantClass
        (ProjectiveLineSquareFiberPullback.Fiber (finite a)) 1) :=
  ProjectiveLineSquareFiberPullback.regular_rigidity ha z hz htotal

theorem concentrated_two_has_the_correct_absolute_total (a : ℂ) :
    SingularSupports.forget Point (fiber (finite a) : Set Point) 2
      (ProjectiveLineFiniteSupportGysin.supportedGysin (fiber (finite a))
        ((2 : ℚ) • SingularFiniteSupport.deltaClass (fiber (finite a))
          (ProjectiveLineSquareFiberPullback.positiveRoot a))) = (2 : ℚ) • coverGenerator := by
  change ProjectiveLineFiniteSupportGysin.gysin (fiber (finite a))
    ((2 : ℚ) • SingularFiniteSupport.deltaClass (fiber (finite a))
      (ProjectiveLineSquareFiberPullback.positiveRoot a)) = _
  rw [map_smul, ProjectiveLineFiniteSupportGysin.gysin_deltaClass]

theorem concentrated_two_fails_actual_supported_deck_symmetry (a : ℂ) (ha : a ≠ 0) :
    ProjectiveLineSquareFiberPullback.deckPull (finite a) 2
      (ProjectiveLineFiniteSupportGysin.supportedGysin (fiber (finite a))
        ((2 : ℚ) • SingularFiniteSupport.deltaClass (fiber (finite a))
          (ProjectiveLineSquareFiberPullback.positiveRoot a))) ≠
    ProjectiveLineFiniteSupportGysin.supportedGysin (fiber (finite a))
      ((2 : ℚ) • SingularFiniteSupport.deltaClass (fiber (finite a))
        (ProjectiveLineSquareFiberPullback.positiveRoot a)) :=
  ProjectiveLineSquareFiberPullback.concentrated_two_not_deck_invariant a ha

theorem concentrated_two_is_not_the_actual_regular_supported_pullback
    (a : ℂ) (ha : a ≠ 0) :
    ProjectiveLineFiniteSupportGysin.supportedGysin (fiber (finite a))
      ((2 : ℚ) • SingularFiniteSupport.deltaClass (fiber (finite a))
        (ProjectiveLineSquareFiberPullback.positiveRoot a)) ≠
      ProjectiveLineSquareFiberPullback.pulledThom (finite a) := by
  intro h
  apply concentrated_two_fails_actual_supported_deck_symmetry a ha
  exact (congrArg (ProjectiveLineSquareFiberPullback.deckPull (finite a) 2) h).trans
    ((ProjectiveLineSquareFiberPullback.pulledThom_deck_invariant (finite a)).trans h.symm)

theorem regular_forgetting_is_not_injective (a : ℂ) (ha : a ≠ 0) :
    ¬ Function.Injective (SingularSupports.forget Point (fiber (finite a) : Set Point) 2) := by
  apply ProjectiveLineFiniteSupportGysin.forget_not_injective (fiber (finite a))
    (ProjectiveLineSquareFiberPullback.positiveRoot a) (ProjectiveLineSquareFiberPullback.negativeRoot a)
  intro h
  exact roots_distinct ha (finite_injective (congrArg Subtype.val h))

theorem actual_regular_supported_pullback_has_both_coefficients_one
    (a : ℂ) (ha : a ≠ 0) (x : ProjectiveLineSquareFiberPullback.Fiber (finite a)) :
    ProjectiveLineSquareFiberPullback.localWeights (finite a)
      (ProjectiveLineSquareFiberPullback.pulledThom (finite a)) x = 1 :=
  ProjectiveLineSquareFiberPullback.unramified_coordinates a ha x

theorem actual_infinity_chart_square_and_original_relative_diagram :
    ComplexSquareThom.squareMap ≫ ProjectiveLineInfinityRamification.chartMap =
      ProjectiveLineInfinityRamification.chartMap ≫ pointMap ∧
    ProjectiveLineInfinityRamification.relativePullback ≫
      ProjectiveLineInfinityRamification.chartPullback =
        ProjectiveLineInfinityRamification.chartPullback ≫ ComplexSquareThom.localRelativePullback :=
  ⟨ProjectiveLineInfinityRamification.chartMap_naturality,
    ProjectiveLineInfinityRamification.relativePullback_chart⟩

theorem original_infinity_supported_map_is_twice_identity
    (z : ProjectiveLineInfinityRamification.SupportedH2) :
    ProjectiveLineInfinityRamification.supportedPull 2 z = (2 : ℚ) • z :=
  ProjectiveLineInfinityRamification.supportedPull_square z

theorem actual_weighted_native_source_has_point_coefficients_and_total_two
    (p : Point) (x : ProjectiveLineSquareFiberGysin.Fiber p) :
    SingularFiniteSupport.coordinates (fiber p)
      (ProjectiveLineSquareFiberGysin.weightedFiberClass p) x =
        (ProjectiveLineSquareFiberGysin.localWeight x.val : ℚ) ∧
    SingularFiniteSupport.sumCoordinates (fiber p)
      (ProjectiveLineSquareFiberGysin.weightedFiberClass p) = 2 :=
  ⟨ProjectiveLineSquareFiberGysin.weightedFiberClass_coordinates p x,
    ProjectiveLineSquareFiberGysin.weightedFiberClass_mass p⟩

theorem every_actual_supported_point_pullback_is_the_weighted_fiber_gysin (p : Point) :
    ProjectiveLineSquareFiberPullback.pulledThom p =
      ProjectiveLineFiniteSupportGysin.supportedGysin (fiber p)
        (ProjectiveLineSquareFiberGysin.weightedFiberClass p) :=
  ProjectiveLineSquareFiberGysin.supported_pullback_unit p

theorem every_singleton_h0_class_obeys_the_original_supported_pullback_law
    (p : Point) (z : ProjectiveLineSupportedPoint.PointH0 p) :
    ProjectiveLineSquareFiberPullback.fiberPull p 2
      (ProjectiveLineSupportedPoint.supportedGysin p z) =
      ProjectiveLineFiniteSupportGysin.supportedGysin (fiber p)
        (SingularFiniteSupport.pointCoordinates p z •
          ProjectiveLineSquareFiberGysin.weightedFiberClass p) :=
  ProjectiveLineSquareFiberGysin.supported_pullback p z

theorem branch_weights_two_and_other_source_weights_one (a : ℂ) (ha : a ≠ 0) :
    ProjectiveLineSquareFiberGysin.localWeight (finite 0) = 2 ∧
    ProjectiveLineSquareFiberGysin.localWeight infinity = 2 ∧
    ProjectiveLineSquareFiberGysin.localWeight (finite a) = 1 :=
  ⟨ProjectiveLineSquareFiberGysin.localWeight_zero,
    ProjectiveLineSquareFiberGysin.localWeight_infinity,
    ProjectiveLineSquareFiberGysin.localWeight_finite ha⟩

theorem original_scheme_fiber_contains_exactly_all_scheme_preimages
    (x y : ProjectiveLineSquareFiberChow.scheme) :
    x ∈ ProjectiveLineSquareFiberChow.schemeFiber y ↔ ProjectiveLineSquare.square ℂ x = y :=
  ProjectiveLineSquareFiberChow.mem_schemeFiber_iff x y

theorem actual_scheme_lengths_are_two_at_branches_and_one_elsewhere (a : ℂ) (ha : a ≠ 0) :
    finiteFiberMultiplicity cover (projectiveLineZero ℂ) = 2 ∧
    finiteFiberMultiplicity cover (projectiveLineInfinity ℂ) = 2 ∧
    finiteFiberMultiplicity cover (ProjectiveLineAffineChart.center ℂ a) = 1 :=
  ⟨ProjectiveLineSquareFiberChow.finiteFiberMultiplicity_zero,
    ProjectiveLineSquareFiberChow.finiteFiberMultiplicity_infinity,
    ProjectiveLineSquareFiberChow.finiteFiberMultiplicity_center a ha⟩

theorem all_actual_scheme_source_points_are_closed_with_residue_degree_one
    (y : scheme) (hy : y ≠ genericPoint scheme) (x : scheme) (hx : cover x = y) :
    IsClosed ({x} : Set scheme) ∧ residueFieldDegree cover x = 1 ∧
    (∑ q ∈ ProjectiveLineSquareFiberChow.schemeFiber y, finiteFiberMultiplicity cover q) = 2 :=
  ⟨ProjectiveLineSquareFiberChow.source_isClosed y hy x hx,
    ProjectiveLineSquareFiberChow.residueDegree_eq_one y hy x hx,
    ProjectiveLineSquareFiberChow.fiberMultiplicitySum y hy⟩

theorem every_native_fiber_point_is_matched_to_every_scheme_fiber_point
    (p : Point) (x : ProjectiveLineSquareFiberGysin.Fiber p) :
    (ProjectiveLineSquareFiberCycle.nativeFiberEquiv p x).val = schemePoint x.val ∧
    Function.Bijective (ProjectiveLineSquareFiberCycle.nativeFiberEquiv p) :=
  ⟨ProjectiveLineSquareFiberCycle.nativeFiberEquiv_apply p x,
    (ProjectiveLineSquareFiberCycle.nativeFiberEquiv p).bijective⟩

theorem actual_supported_coefficients_equal_original_scheme_lengths
    (p : Point) (x : ProjectiveLineSquareFiberGysin.Fiber p) :
    ProjectiveLineSquareFiberGysin.localWeight x.val =
      finiteFiberMultiplicity cover (schemePoint x.val) ∧
    ProjectiveLineSquareFiberPullback.localWeights p
      (ProjectiveLineSquareFiberPullback.pulledThom p) x =
        (finiteFiberMultiplicity cover (schemePoint x.val) : ℚ) :=
  ⟨ProjectiveLineSquareFiberCycle.localWeight_eq_multiplicity x.val,
    ProjectiveLineSquareFiberCycle.nativeLocalCoefficient_eq_multiplicity p x⟩

theorem actual_raw_and_graded_representatives_are_the_same_original_pullback (p : Point) :
    finiteFiberPullback cover ℚ (ProjectiveLineSquareFiberCycle.pointRepresentative p).val =
      (ProjectiveLineSquareFiberCycle.fiberRepresentative p).val ∧
    gradedFiniteFiberPullback cover ℂ ℚ (projectiveLine ℂ ↘ Spec (.of ℂ)) 0
      (ProjectiveLineSquareFiberCycle.pointRepresentative p) =
        ProjectiveLineSquareFiberCycle.sourceFiberRepresentative p :=
  ⟨ProjectiveLineSquareFiberCycle.finiteFiberPullback_pointRepresentative p,
    ProjectiveLineSquareFiberCycle.gradedFiniteFiberPullback_pointRepresentative p⟩

theorem original_ordinary_quotient_retains_the_same_weighted_fiber (p : Point) :
    actualPull (pointClass p) = rationalClassMap (ProjectiveLineSquareChow.sourceDimension ℂ) 0
      (ProjectiveLineSquareFiberCycle.sourceFiberRepresentative p) ∧
    sourceComparison (actualPull (pointClass p)) =
      ∑ x : ProjectiveLineSquareFiberGysin.Fiber p,
        (ProjectiveLineSquareFiberGysin.localWeight x.val : ℚ) • pointClass x.val :=
  ⟨ProjectiveLineSquareFiberCycle.actualPull_pointClass p,
    ProjectiveLineSquareFiberCycle.chowEquiv_pull_pointClass p⟩

theorem supported_comparison_binds_the_actual_original_chow_pullback (p : Point) :
    SingularSupports.forget Point (fiber p : Set Point) 2
      (ProjectiveLineSquareFiberPullback.pulledThom p) =
        model.cycleClass (sourceComparison (actualPull (pointClass p))) ∧
    upstairsCycleClass (upstairsCycles p ()) =
      SingularSupports.forget Point (fiber p : Set Point) 2
        (ProjectiveLineSquareFiberPullback.pulledThom p) :=
  ⟨ProjectiveLineSquareFiberCycle.actualPull_supported_cycleClass_comparison p,
    supported_fiber_comparison p⟩

theorem actual_weighted_fiber_supplies_the_unchanged_complete_target (p : Point) :
    upstairsCycles p () = actualPull (pointClass p) ∧
    upstairsCycleClass (upstairsCycles p ()) =
      (transfer p).pull (basis.equivFun.symm (fun i ↦ (1 : Matrix Unit Unit ℚ) i ()) : Betti) ∧
    FiniteCoverageCertificate.check (certificate p) = true ∧
    (certificate p).cycles () = pointClass p ∧
    RationalHodgeConjectureAt ProjectiveLineCoverageCertificate.model :=
  ⟨upstairsCycles_eq_actualPull p (), upstairs_columns p (), accepted p,
    normalized_cycles p (), model_satisfies_from_actual_fiber p⟩

theorem global_rank_two_is_distinct_from_regular_local_weight_one (p : Point) (a : ℂ) (ha : a ≠ 0) :
    (transfer p).degree = 2 ∧ (∀ x : scheme, (transfer p).degree = cover.finrank x) ∧
    finiteFiberMultiplicity cover (ProjectiveLineAffineChart.center ℂ a) = 1 :=
  ⟨degree_eq_two p, degree_eq_geometric_rank p,
    ProjectiveLineSquareFiberChow.finiteFiberMultiplicity_center a ha⟩

theorem unnormalized_original_push_does_not_supply_the_unit_column (p : Point) :
    model.cycleClass (actualPush (upstairsCycles p ())) ≠
      (basis.equivFun.symm (fun i ↦ (1 : Matrix Unit Unit ℚ) i ()) : Betti) := by
  intro h
  have hmass : model.cycleClass (actualPush (upstairsCycles p ())) =
      (2 : ℚ) • coverGenerator := by
    rw [upstairsCycles_eq_actualPull p (), geometric_chow_push_pull p, map_smul,
      pointClass_cycleClass, degree_eq_two p]
    norm_num
  have hbad : (2 : ℚ) • coverGenerator = coverGenerator :=
    hmass.symm.trans (h.trans (target_column ()))
  have hc := congrArg (fun x : Betti ↦ h2Equiv x) hbad
  rw [map_smul, h2Equiv_coverGenerator] at hc
  norm_num at hc

meta section

private def isProjectModule (name : Lean.Name) : Bool :=
  name == `HodgeConjecture || (`HodgeConjecture).isPrefixOf name

/-- Check every upstream import edge, including private modules omitted by the
current environment. Base `.olean` metadata preserves original import headers;
only missing/unloaded upstream headers are read, never their private bodies.
Returned regions stay retained; this audit never explicitly frees mappings. -/
private partial def checkUpstreamImports (env : Lean.Environment)
    (pending : List Lean.Name) (seen : Lean.NameSet)
    (regions : Array Lean.CompactedRegion) :
    IO (Lean.NameSet × Array Lean.CompactedRegion) := do
  match pending with
  | [] => pure (seen, regions)
  | name :: rest =>
    if seen.contains name then checkUpstreamImports env rest seen regions
    else
      if isProjectModule name then
        throw <| IO.userError s!"Project module {name} entered upstream import closure"
      let readHeader := do
        let (data, region) ← Lean.readModuleData (← Lean.findOLean name)
        pure (data, regions.push region)
      let (data, regions) ← match env.getModuleIdx? name with
        | some idx =>
            if env.header.modules[idx]!.hasData then
              pure (env.header.moduleData[idx]!, regions)
            else readHeader
        | none => readHeader
      let dependencies := data.imports.toList.map (·.module)
      for dependency in dependencies do
        if isProjectModule dependency then
          throw <| IO.userError s!"Upstream module {name} imports project module {dependency}"
      checkUpstreamImports env (dependencies ++ rest) (seen.insert name) regions

/-- The exact project-origin projection of checked declaration dependencies.
All project private bodies are required below. Every omitted upstream origin
is checked to have no project imports, so no path through it can return here. -/
private partial def visitProjectDeclarations (env : Lean.Environment)
    (pending : List Lean.Name) (seen : Lean.NameSet) : Except String Lean.NameSet :=
  match pending with
  | [] => .ok seen
  | name :: rest =>
    if seen.contains name then visitProjectDeclarations env rest seen
    else do
      let isProject := match env.getModuleIdxFor? name with
        | some idx => isProjectModule env.header.modules[idx]!.module
        | none => false
      let inspectBody := isProject || (env.getModuleIdxFor? name).isNone
      let dependencies ←
        if inspectBody then do
          let info ← match env.checked.get.find? name with
            | some info => pure info
            | none => throw s!"Missing checked project/local declaration {name}"
          if isProject && info.isAxiom then
            throw s!"Project declaration {name} is an axiom or has an erased body"
          let typeDependencies := info.type.getUsedConstants.toList
          if info.hasValue (allowOpaque := true) then
            let value ← match info.value? (allowOpaque := true) with
              | some value => pure value
              | none => throw s!"Missing checked definition/theorem body for {name}"
            pure (typeDependencies ++ value.getUsedConstants.toList)
          else
            match info with
            | .inductInfo inductiveInfo => pure (typeDependencies ++ inductiveInfo.ctors)
            | _ => pure typeDependencies
        else pure []
      visitProjectDeclarations env (dependencies ++ rest) (seen.insert name)

private def projectDependencies (env : Lean.Environment)
    (endpoint : Lean.Name) : Except String Lean.NameSet :=
  visitProjectDeclarations (env.setExporting false) [endpoint] {}

end

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  unless env.header.isModule do
    throwError "Project dependency audit must use Lean module mode"
  unless env.header.moduleData.size = env.header.modules.size do
    throwError "Imported module data and origin indices are misaligned"
  let mut projectCount : Nat := 0
  for idx in [:env.header.modules.size] do
    let effective := env.header.modules[idx]!
    if isProjectModule effective.module then
      projectCount := projectCount + 1
      unless effective.importAll && effective.hasData do
        throwError "Project private bodies not fully imported for {effective.module}"
  unless projectCount > 0 do
    throwError "No project modules were checked for private-body coverage"
  let upstream := env.header.modules.toList.filterMap fun effective ↦
    if isProjectModule effective.module then none else some effective.module
  let (checkedUpstream, metadataRegions) ← liftIO (checkUpstreamImports env upstream {} #[])
  logInfo m!"PASS complete project-body visibility and upstream boundary: {projectCount} project modules; {checkedUpstream.toList.length} upstream metadata nodes; {metadataRegions.size} additional exported headers"

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  let declarations := [
    `HodgeConjecture.SingularSupportsPullback.pairCondition,
    `HodgeConjecture.SingularSupportsPullback.pullbackComplex,
    `HodgeConjecture.SingularSupportsPullback.pullbackComplex_val,
    `HodgeConjecture.SingularSupportsPullback.pullback_comp,
    `HodgeConjecture.SingularSupportsPullback.pullback_id,
    `HodgeConjecture.SingularSupportsPullback.pullback_equalityEquiv,
    `HodgeConjecture.SingularSupportsPullback.pullback_forget,
    `HodgeConjecture.SingularSupportsPullback.extension_naturality,
    `HodgeConjecture.SingularSupportsPullback.pullback_deck_invariant,
    `HodgeConjecture.SingularSupportsPullback.pullback_singletonExtension,
    `HodgeConjecture.SingularSupportsPullback.pullback_assemble_of_fiberSupports,
    `HodgeConjecture.SingularSupportsPullback.fiberAssembly,
    `HodgeConjecture.SingularSupportsPullback.pullback_assemble_map,
    `HodgeConjecture.ProjectiveLineSquareFiber.mem_fiber_iff,
    `HodgeConjecture.ProjectiveLineSquareFiber.fiber_preimage,
    `HodgeConjecture.ProjectiveLineSquareFiber.fiber_card_finite,
    `HodgeConjecture.ProjectiveLineSquareFiber.fiber_card_zero,
    `HodgeConjecture.ProjectiveLineSquareFiber.fiber_card_infinity,
    `HodgeConjecture.ProjectiveLineSquareFiber.deck_square,
    `HodgeConjecture.ProjectiveLineSquareFiber.deckPermutation,
    `HodgeConjecture.ProjectiveLineSquareFiber.deck_cohomologyPullback,
    `HodgeConjecture.ProjectiveLineAffinePointTransport.complement_contractible,
    `HodgeConjecture.ProjectiveLineAffinePointTransport.forget_bijective,
    `HodgeConjecture.ProjectiveLineAffinePointTransport.unitThom,
    `HodgeConjecture.ProjectiveLineAffinePointTransport.singletonPullOfImage_unit,
    `HodgeConjecture.ProjectiveLineInfinityRamification.relativePullback,
    `HodgeConjecture.ProjectiveLineInfinityRamification.chartMap_naturality,
    `HodgeConjecture.ProjectiveLineInfinityRamification.relativePullback_chart,
    `HodgeConjecture.ProjectiveLineInfinityRamification.chartComparison_naturality,
    `HodgeConjecture.ProjectiveLineInfinityRamification.supportedPull_square,
    `HodgeConjecture.ProjectiveLineInfinityRamification.gysin_pullback,
    `HodgeConjecture.ProjectiveLineSquareFiberPullback.fiberPull,
    `HodgeConjecture.ProjectiveLineSquareFiberPullback.fiberPull_forget,
    `HodgeConjecture.ProjectiveLineSquareFiberPullback.pulledThom_deck_invariant,
    `HodgeConjecture.ProjectiveLineSquareFiberPullback.deck_singletonExtension_unit,
    `HodgeConjecture.ProjectiveLineSquareFiberPullback.deck_supportedGysin,
    `HodgeConjecture.ProjectiveLineSquareFiberPullback.coefficients_supportedGysin,
    `HodgeConjecture.ProjectiveLineSquareFiberPullback.unramified_weights_equal,
    `HodgeConjecture.ProjectiveLineSquareFiberPullback.concentrated_two_not_deck_invariant,
    `HodgeConjecture.ProjectiveLineSquareFiberPullback.regular_rigidity,
    `HodgeConjecture.ProjectiveLineSquareFiberPullback.pulledThom_forget,
    `HodgeConjecture.ProjectiveLineSquareFiberPullback.unramified_pullback_unit,
    `HodgeConjecture.ProjectiveLineSquareFiberPullback.unramified_coordinates,
    `HodgeConjecture.ProjectiveLineSquareFiberGysin.localWeight,
    `HodgeConjecture.ProjectiveLineSquareFiberGysin.weightedFiberClass,
    `HodgeConjecture.ProjectiveLineSquareFiberGysin.weightedFiberClass_coordinates,
    `HodgeConjecture.ProjectiveLineSquareFiberGysin.weightedFiberClass_regular,
    `HodgeConjecture.ProjectiveLineSquareFiberGysin.weightedFiberClass_mass,
    `HodgeConjecture.ProjectiveLineSquareFiberGysin.singletonFiber_forget_injective,
    `HodgeConjecture.ProjectiveLineSquareFiberGysin.infinity_pullback_forget,
    `HodgeConjecture.ProjectiveLineSquareFiberGysin.supported_pullback_unit,
    `HodgeConjecture.ProjectiveLineSquareFiberGysin.supported_pullback,
    `HodgeConjecture.ProjectiveLineSquareFiberGysin.supported_pullback_coordinates,
    `HodgeConjecture.ProjectiveLineSquareFiberChow.schemeFiber,
    `HodgeConjecture.ProjectiveLineSquareFiberChow.schemeFiberEquiv,
    `HodgeConjecture.ProjectiveLineSquareFiberChow.source_isClosed,
    `HodgeConjecture.ProjectiveLineSquareFiberChow.residueDegree_eq_one,
    `HodgeConjecture.ProjectiveLineSquareFiberChow.fiberMultiplicitySum,
    `HodgeConjecture.ProjectiveLineSquareFiberChow.finiteFiberMultiplicity_center,
    `HodgeConjecture.ProjectiveLineSquareFiberChow.finiteFiberPullback_point,
    `HodgeConjecture.ProjectiveLineSquareFiberChow.gradedFiniteFiberPullback_point,
    `HodgeConjecture.ProjectiveLineSquareFiberChow.actualPull_pointClass,
    `HodgeConjecture.ProjectiveLineSquareFiberChow.chowEquiv_pull_pointClass,
    `HodgeConjecture.ProjectiveLineSquareFiberCycle.closedPointEquiv,
    `HodgeConjecture.ProjectiveLineSquareFiberCycle.schemePoint_injective,
    `HodgeConjecture.ProjectiveLineSquareFiberCycle.nativeFiberEquiv,
    `HodgeConjecture.ProjectiveLineSquareFiberCycle.localWeight_eq_multiplicity,
    `HodgeConjecture.ProjectiveLineSquareFiberCycle.nativeLocalCoefficient_eq_multiplicity,
    `HodgeConjecture.ProjectiveLineSquareFiberCycle.fiberRepresentative_eq_schemeFiberCycle,
    `HodgeConjecture.ProjectiveLineSquareFiberCycle.finiteFiberPullback_pointRepresentative,
    `HodgeConjecture.ProjectiveLineSquareFiberCycle.gradedFiniteFiberPullback_pointRepresentative,
    `HodgeConjecture.ProjectiveLineSquareFiberCycle.actualPull_pointClass,
    `HodgeConjecture.ProjectiveLineSquareFiberCycle.chowEquiv_pull_pointClass,
    `HodgeConjecture.ProjectiveLineSquareFiberCycle.supported_cycleClass_comparison,
    `HodgeConjecture.ProjectiveLineSquareFiberCycle.actualPull_supported_cycleClass_comparison,
    `HodgeConjecture.ProjectiveLineSquareFiberComparison.transfer,
    `HodgeConjecture.ProjectiveLineSquareFiberComparison.upstairsCycles,
    `HodgeConjecture.ProjectiveLineSquareFiberComparison.upstairsCycles_eq_actualPull,
    `HodgeConjecture.ProjectiveLineSquareFiberComparison.supported_fiber_comparison,
    `HodgeConjecture.ProjectiveLineSquareFiberComparison.upstairs_columns,
    `HodgeConjecture.ProjectiveLineSquareFiberComparison.certificate,
    `HodgeConjecture.ProjectiveLineSquareFiberComparison.accepted,
    `HodgeConjecture.ProjectiveLineSquareFiberComparison.normalized_cycles,
    `HodgeConjecture.ProjectiveLineSquareFiberComparison.model_satisfies_from_actual_fiber,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.unchanged_full_model_basis_source_and_original_maps,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.actual_pair_pullback_evaluates_original_cochains,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.original_supported_pullback_is_identity_and_composable,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.actual_pullback_commutes_with_original_forgetting,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.finite_assembly_naturality_uses_actual_fiber_pullbacks,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.actual_fiber_is_the_full_original_point_preimage,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.branch_supports_are_singletons_and_regular_supports_have_two_points,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.original_affine_deck_map_lies_over_the_actual_square,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.original_deck_permutation_exchanges_the_actual_roots,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.singleton_affine_pullback_transports_actual_thom_units,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.actual_supported_pullback_is_deck_invariant,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.original_deck_action_commutes_with_finite_supported_gysin,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.supported_symmetry_forces_equal_coefficients_before_total_degree,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.symmetry_and_independent_total_determine_regular_coefficients,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.concentrated_two_has_the_correct_absolute_total,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.concentrated_two_fails_actual_supported_deck_symmetry,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.concentrated_two_is_not_the_actual_regular_supported_pullback,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.regular_forgetting_is_not_injective,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.actual_regular_supported_pullback_has_both_coefficients_one,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.actual_infinity_chart_square_and_original_relative_diagram,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.original_infinity_supported_map_is_twice_identity,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.actual_weighted_native_source_has_point_coefficients_and_total_two,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.every_actual_supported_point_pullback_is_the_weighted_fiber_gysin,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.every_singleton_h0_class_obeys_the_original_supported_pullback_law,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.branch_weights_two_and_other_source_weights_one,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.original_scheme_fiber_contains_exactly_all_scheme_preimages,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.actual_scheme_lengths_are_two_at_branches_and_one_elsewhere,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.all_actual_scheme_source_points_are_closed_with_residue_degree_one,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.every_native_fiber_point_is_matched_to_every_scheme_fiber_point,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.actual_supported_coefficients_equal_original_scheme_lengths,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.actual_raw_and_graded_representatives_are_the_same_original_pullback,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.original_ordinary_quotient_retains_the_same_weighted_fiber,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.supported_comparison_binds_the_actual_original_chow_pullback,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.actual_weighted_fiber_supplies_the_unchanged_complete_target,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.global_rank_two_is_distinct_from_regular_local_weight_one,
    `HodgeConjecture.ProjectiveLineSquareFiberVerification.unnormalized_original_push_does_not_supply_the_unit_column]
  unless declarations.length = 120 ∧ declarations.eraseDups.length = 120 do
    throwError "Expected exactly 120 distinct actual square-fiber audit declarations"
  for declaration in declarations do
    unless env.contains declaration do
      throwError "Missing actual square-fiber audit declaration {declaration}"
    let axioms ← Lean.collectAxioms declaration
    for name in axioms do
      unless permitted.contains name do
        throwError "Unexpected axiom {name} in {declaration}"
    logInfo m!"PASS standard-three axiom boundary: {declaration}; {axioms.toList}"

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let oldAbsoluteResults := [
    `HodgeConjecture.ProjectiveLineSquarePullback.cohomologyPullback_square,
    `HodgeConjecture.ProjectiveLineSquarePullback.cohomologyPullback_square_eq,
    `HodgeConjecture.ProjectiveLineSquarePullback.canonical_cohomologyPullback_square]
  let preTotalOrigins := [
    `HodgeConjecture.Realization.Betti.ProjectiveLineSquareRamification,
    `HodgeConjecture.Realization.Betti.ProjectiveLineSquareGysin,
    `HodgeConjecture.Realization.Betti.Examples.ComplexSquareThom,
    `HodgeConjecture.Realization.Betti.Examples.CircleSquare]
  let preTotalEndpoints := [
    `HodgeConjecture.ProjectiveLineSquareFiberPullback.unramified_weights_equal,
    `HodgeConjecture.ProjectiveLineSquareFiberPullback.regular_rigidity,
    `HodgeConjecture.ProjectiveLineSquareFiberPullback.concentrated_two_not_deck_invariant]
  let preTotalResults := [
    `HodgeConjecture.ProjectiveLineSquare.square_finrank,
    `HodgeConjecture.SchemeCycles.finiteFiberDegree_eq_sum,
    `HodgeConjecture.SchemeCycles.finiteFiberDegree_eq_finrank]
  let genericEndpoint := `HodgeConjecture.SingularSupportsPullback.pullback_assemble_map
  let infinityEndpoint := `HodgeConjecture.ProjectiveLineInfinityRamification.supportedPull_square
  let uniformEndpoint := `HodgeConjecture.ProjectiveLineSquareFiberGysin.supported_pullback_unit
  let nativeEndpoints := genericEndpoint :: infinityEndpoint :: uniformEndpoint :: preTotalEndpoints
  unless oldAbsoluteResults.length = 3 ∧ preTotalOrigins.length = 4 ∧
      preTotalResults.length = 3 ∧ nativeEndpoints.length = 6 do
    throwError "Expected three old absolute results, four total-degree origins, three rank/fiber laws and six native boundaries"
  for name in oldAbsoluteResults ++ preTotalResults do
    unless env.contains name do
      throwError "Missing old absolute-square witness {name}"
  for endpoint in nativeEndpoints do
    unless env.contains endpoint do
      throwError "Missing square-fiber native endpoint {endpoint}"
    let closure ← match projectDependencies env endpoint with
      | .ok closure => pure closure
      | .error message => throwError "{message}"
    for name in oldAbsoluteResults do
      if closure.contains name then
        throwError "Old absolute degree shortcut entered {endpoint}: {name}"
    if preTotalEndpoints.contains endpoint then
      for name in preTotalResults do
        if closure.contains name then
          throwError "Rank/fiber total-degree law entered pre-total symmetry/rigidity {endpoint}: {name}"
    let forbiddenUses := closure.toList.filter fun name ↦
      match env.getModuleIdxFor? name with
      | some idx =>
          let origin := env.header.moduleNames[idx]!
          let isGeneric := endpoint == genericEndpoint
          let isPreTotal := preTotalEndpoints.contains endpoint
          let isInfinity := endpoint == infinityEndpoint
          let isGysinOrigin := decide (1 < (origin.toString.splitOn "Gysin").length)
          (`HodgeConjecture.Realization.Chow).isPrefixOf origin ||
            (`HodgeConjecture.Realization.DeRham).isPrefixOf origin ||
            (isGeneric && ((`HodgeConjecture.Geometry).isPrefixOf origin ||
              (`HodgeConjecture.Cycles).isPrefixOf origin ||
              (`HodgeConjecture.Inputs).isPrefixOf origin || isGysinOrigin ||
              origin == `HodgeConjecture.Realization.Betti.Examples.ComplexPointThom ||
              origin == `HodgeConjecture.Realization.Betti.Examples.ComplexSquareThom)) ||
            (isPreTotal && preTotalOrigins.contains origin) ||
            (isInfinity && origin == `HodgeConjecture.Realization.Betti.ProjectiveLineSquareRamification)
      | none => false
    unless forbiddenUses.isEmpty do
      throwError "Forbidden realization/degree route entered {endpoint}: {forbiddenUses}"
    logInfo m!"PASS independent square-fiber native core: {endpoint}"
    if endpoint == infinityEndpoint then
      for name in [
          `HodgeConjecture.ComplexSquareThom.localPull_square,
          `HodgeConjecture.ProjectiveLineInfinityRamification.chartMap_naturality,
          `HodgeConjecture.ProjectiveLineInfinityRamification.relativePullback_chart,
          `HodgeConjecture.ProjectiveLineInfinityGysin.chartPullback_eq_original] do
        unless closure.contains name do
          throwError "Infinity local ramification lost original chart/Thom input {name}"
        logInfo m!"PASS required infinity-local dependency: {name}"

-- Separate command budgets preserve every exclusion and positive proof-route check.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let lengthEndpoint := `HodgeConjecture.ProjectiveLineSquareFiberChow.finiteFiberMultiplicity_center
  let lengthClosure ← match projectDependencies env lengthEndpoint with
    | .ok closure => pure closure
    | .error message => throwError "{message}"
  let forbiddenLengthUses := lengthClosure.toList.filter fun name ↦
    match env.getModuleIdxFor? name with
    | some idx =>
        let origin := env.header.moduleNames[idx]!
        (`HodgeConjecture.Realization.Betti).isPrefixOf origin ||
          (`HodgeConjecture.Realization.DeRham).isPrefixOf origin
    | none => false
  unless forbiddenLengthUses.isEmpty do
    throwError "Native realization entered the independent scheme-length proof: {forbiddenLengthUses}"
  logInfo m!"PASS independent original scheme-fiber lengths: {lengthEndpoint}"
  for name in [
      `HodgeConjecture.SchemeCycles.finiteFiberMultiplicity_pos,
      `HodgeConjecture.SchemeCycles.finiteFiberDegree_eq_sum,
      `HodgeConjecture.SchemeCycles.finiteFiberDegree_eq_finrank,
      `HodgeConjecture.ProjectiveLineSquare.square_finrank] do
    unless lengthClosure.contains name do
      throwError "Actual local-length proof lost positive length/rank input {name}"
    logInfo m!"PASS required original local-length dependency: {name}"
  let coefficientEndpoint :=
    `HodgeConjecture.ProjectiveLineSquareFiberCycle.nativeLocalCoefficient_eq_multiplicity
  let coefficientClosure ← match projectDependencies env coefficientEndpoint with
    | .ok closure => pure closure
    | .error message => throwError "{message}"
  for name in [
      `HodgeConjecture.ProjectiveLineSquareFiberGysin.supported_pullback_coordinates,
      `HodgeConjecture.ProjectiveLineSquareFiberCycle.localWeight_eq_multiplicity,
      `HodgeConjecture.ProjectiveLineSquareFiberChow.finiteFiberMultiplicity_center] do
    unless coefficientClosure.contains name do
      throwError "Native/scheme local-coefficient comparison lost actual input {name}"
    logInfo m!"PASS required local-coefficient dependency: {name}"

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let oldAbsoluteResults := [
    `HodgeConjecture.ProjectiveLineSquarePullback.cohomologyPullback_square,
    `HodgeConjecture.ProjectiveLineSquarePullback.cohomologyPullback_square_eq,
    `HodgeConjecture.ProjectiveLineSquarePullback.canonical_cohomologyPullback_square]
  let finalEndpoint := `HodgeConjecture.ProjectiveLineSquareFiberComparison.model_satisfies_from_actual_fiber
  let forbiddenFinalModules := [
    `HodgeConjecture.Realization.DeRham.ProjectiveLineSquareCoverage,
    `HodgeConjecture.Realization.DeRham.ProjectiveLineRamificationComparison,
    `HodgeConjecture.Realization.DeRham.ProjectiveLineFinitePointComparison,
    `HodgeConjecture.Realization.DeRham.ProjectiveLinePointGysinComparison,
    `HodgeConjecture.Realization.DeRham.ProjectiveLineFiniteSupportComparison]
  unless forbiddenFinalModules.length = 5 do
    throwError "Expected all five older aggregate fixtures"
  for witness in [
      `HodgeConjecture.ProjectiveLineSquareCoverage.model_satisfies_from_square_cover,
      `HodgeConjecture.ProjectiveLineRamificationComparison.model_satisfies_from_ramification,
      `HodgeConjecture.ProjectiveLineFinitePointComparison.model_satisfies_from_finite_point,
      `HodgeConjecture.ProjectiveLinePointGysinComparison.model_satisfies_from_every_point,
      `HodgeConjecture.ProjectiveLineFiniteSupportComparison.model_satisfies_from_nonempty_finite_support] do
    unless env.contains witness do
      throwError "Missing old aggregate witness {witness}"
  let finalClosure ← match projectDependencies env finalEndpoint with
    | .ok closure => pure closure
    | .error message => throwError "{message}"
  for name in oldAbsoluteResults do
    if finalClosure.contains name then
      throwError "Old absolute-square degree result entered actual fiber endpoint: {name}"
  let oldFixtures := finalClosure.toList.filter fun name ↦
    match env.getModuleIdxFor? name with
    | some idx => forbiddenFinalModules.contains env.header.moduleNames[idx]!
    | none => false
  unless oldFixtures.isEmpty do
    throwError "Old aggregate fixture entered actual square-fiber endpoint: {oldFixtures}"
  logInfo m!"PASS independent actual square-fiber aggregate endpoint: {finalEndpoint}"
  let required := [
    `HodgeConjecture.SingularSupportsPullback.pullbackComplex,
    `HodgeConjecture.SingularSupportsPullback.extension_naturality,
    `HodgeConjecture.SingularSupports.assemble_bijective,
    `HodgeConjecture.ProjectiveLineAffinePointTransport.singletonPullOfImage_unit,
    `HodgeConjecture.ProjectiveLineSquareFiber.deck_square,
    `HodgeConjecture.ProjectiveLineSquareFiberPullback.unramified_weights_equal,
    `HodgeConjecture.ProjectiveLineSquareFiberPullback.regular_rigidity,
    `HodgeConjecture.ProjectiveLineInfinityRamification.chartMap_naturality,
    `HodgeConjecture.ProjectiveLineInfinityRamification.relativePullback_chart,
    `HodgeConjecture.ProjectiveLineInfinityRamification.supportedPull_square,
    `HodgeConjecture.ProjectiveLineSquareFiberGysin.supported_pullback_unit,
    `HodgeConjecture.ProjectiveLineSquareFiberChow.finiteFiberMultiplicity_center,
    `HodgeConjecture.ProjectiveLineSquareFiberChow.finiteFiberPullback_point,
    `HodgeConjecture.ProjectiveLineSquareFiberChow.gradedFiniteFiberPullback_point,
    `HodgeConjecture.ProjectiveLineSquareFiberCycle.nativeFiberEquiv,
    `AlgebraicGeometry.pointEquivClosedPoint,
    `HodgeConjecture.ProjectiveLineSquareFiberCycle.localWeight_eq_multiplicity,
    `HodgeConjecture.ProjectiveLineSquareFiberCycle.fiberRepresentative,
    `HodgeConjecture.ProjectiveLineSquareFiberCycle.actualPull_pointClass,
    `HodgeConjecture.ProjectiveLineSquareFiberCycle.actualPull_supported_cycleClass_comparison,
    `HodgeConjecture.ProjectiveLineSquareChow.chowEquiv_symm_classMap,
    `HodgeConjecture.SchemeCycles.rationalClassMap,
    `HodgeConjecture.ProjectiveLineSquare.square_finrank,
    `HodgeConjecture.FiniteCoverageCertificate.of_degree_transfer]
  unless required.length = 24 ∧ required.eraseDups.length = 24 do
    throwError "Expected exactly 24 distinct original square-fiber construction dependencies"
  for name in required do
    unless env.contains name do
      throwError "Missing actual square-fiber dependency {name}"
    unless finalClosure.contains name do
      throwError "Required actual square-fiber dependency {name} missing from {finalEndpoint}"
    logInfo m!"PASS required square-fiber dependency: {name}"

end HodgeConjecture.ProjectiveLineSquareFiberVerification

end
