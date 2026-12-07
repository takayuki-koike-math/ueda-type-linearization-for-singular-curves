module
import all UedaTypeLinearization.ManuscriptParametrizationFoundationsAssembly
import all UedaTypeLinearization.Normalization.AnalyticRootLift
import all UedaTypeLinearization.Normalization.CoefficientCovering
import all UedaTypeLinearization.Normalization.CompactMaximumRigidity
import all UedaTypeLinearization.Normalization.CoveringPeriodicity
import all UedaTypeLinearization.Normalization.CurveMaximum
import all UedaTypeLinearization.Normalization.CurveMetricConsequences
import all UedaTypeLinearization.Normalization.CurvePathTopology
import all UedaTypeLinearization.Normalization.FiniteDiscResolution
import all UedaTypeLinearization.Normalization.FiniteParametrizations
import all UedaTypeLinearization.Normalization.FinitePrimitiveDiscs
import all UedaTypeLinearization.Normalization.FiniteProjection
import all UedaTypeLinearization.Normalization.LocalMaximum
import all UedaTypeLinearization.Normalization.LocalProjection
import all UedaTypeLinearization.Normalization.LogarithmicDisc
import all UedaTypeLinearization.Normalization.LogarithmicRoots
import all UedaTypeLinearization.Normalization.ParametrizationCoverage
import all UedaTypeLinearization.Normalization.ParametrizedDisc
import all UedaTypeLinearization.Normalization.PreparedModel
import all UedaTypeLinearization.Normalization.PrimitiveInjectivity
import all UedaTypeLinearization.Normalization.PrimitivePeriod
import all UedaTypeLinearization.Normalization.ProperParametrization
import all UedaTypeLinearization.Normalization.ProperPowerDisc
import all UedaTypeLinearization.Normalization.PuncturedDiscQuotient
import all UedaTypeLinearization.Normalization.RamifiedRoot
import all UedaTypeLinearization.Normalization.RootLiftFunctions
import all UedaTypeLinearization.Normalization.SurfaceDiscResolution
import all UedaTypeLinearization.Normalization.SurfaceEquivalence
import all UedaTypeLinearization.Normalization.SurfaceModel
import Lean
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
open scoped Manifold ContDiff
example (X : Type) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] :
    Ueda.Background.CompactReducedNormRigidity X :=
  Ueda.Normalization.compactReducedNormRigidity_proved
example (X : Type) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] (C : Set X)
    (hC : Ueda.Geometry.ReducedAnalyticCurve C) : LocallyPathConnectedSpace C :=
  Ueda.Normalization.reducedCurve_locallyPathConnectedSpace C hC

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some si := getStructureInfo? env `Ueda.Geometry.SurfaceCartanCore
    | throwError "Missing analytic core"
  unless si.fieldNames == #[`cartanB] do throwError "Analytic core changed"
  for name in #[`Ueda.Manuscript.theorem_1_1_parametrization_foundations,
      `Ueda.Manuscript.theorem_1_1_parametrization_foundations_arbitrary,
      `Ueda.Manuscript.theorem_1_2_parametrization_foundations,
      `Ueda.Manuscript.theorem_1_2_parametrization_foundations_arbitrary] do
    let some (.thmInfo c) := env.find? name | throwError "Missing endpoint: {name}"
    unless c.type.getUsedConstants.contains `Ueda.Geometry.SurfaceCartanCore do
      throwError "Expected one-field Cartan core: {name}"
    unless c.type.getUsedConstants.contains `Ueda.OrdinaryGluing.ordinaryPicardTheory do
      throwError "Constructed Picard model missing: {name}"
    let isTorsion := name.toString.startsWith "Ueda.Manuscript.theorem_1_1_"
    for n in #[`Ueda.Background.CurveNormalizationOneDimensionalConsequences,
        `Ueda.Background.LojasiewiczCompactCurveTriangulation] do
      if c.type.getUsedConstants.contains n == isTorsion then
        throwError "Incorrect endpoint boundary: {name}, {n}"
    for bad in #[`Ueda.Background.OkaSecondCoherence, `Ueda.Geometry.SurfaceOkaCore,
        `Ueda.Background.ReducedCurveLocalEquations, `Ueda.Background.PlaneHolomorphicAnalytic,
        `Ueda.Background.PlaneWeierstrassPreparation, `Ueda.Background.RegularLocalFactoriality,
        `Ueda.Background.OrdinaryLineBundleClassification, `Ueda.Background.SurfaceFlatNeighborhoodExtension,
        `Ueda.Background.UnitaryPicardEuclideanPresentation, `Ueda.Background.CompactCurveFlatMetric,
        `Ueda.Background.CompactRiemannFlatMetric, `Ueda.Background.FlatHomExponential,
        `Ueda.Background.CompactReducedNormRigidity, `Ueda.Literature.ReferenceMetricUeda] do
      if c.type.getUsedConstants.contains bad then throwError "Old independent input: {name}, {bad}"
    logInfo m!"ROUND83 MANUSCRIPT ENDPOINT PASSED {name}: {c.type}"
  let owned : Array Name := #[`UedaTypeLinearization.ManuscriptParametrizationFoundationsAssembly, `UedaTypeLinearization.Normalization.AnalyticRootLift, `UedaTypeLinearization.Normalization.CoefficientCovering, `UedaTypeLinearization.Normalization.CompactMaximumRigidity, `UedaTypeLinearization.Normalization.CoveringPeriodicity, `UedaTypeLinearization.Normalization.CurveMaximum, `UedaTypeLinearization.Normalization.CurveMetricConsequences, `UedaTypeLinearization.Normalization.CurvePathTopology, `UedaTypeLinearization.Normalization.FiniteDiscResolution, `UedaTypeLinearization.Normalization.FiniteParametrizations, `UedaTypeLinearization.Normalization.FinitePrimitiveDiscs, `UedaTypeLinearization.Normalization.FiniteProjection, `UedaTypeLinearization.Normalization.LocalMaximum, `UedaTypeLinearization.Normalization.LocalProjection, `UedaTypeLinearization.Normalization.LogarithmicDisc, `UedaTypeLinearization.Normalization.LogarithmicRoots, `UedaTypeLinearization.Normalization.ParametrizationCoverage, `UedaTypeLinearization.Normalization.ParametrizedDisc, `UedaTypeLinearization.Normalization.PreparedModel, `UedaTypeLinearization.Normalization.PrimitiveInjectivity, `UedaTypeLinearization.Normalization.PrimitivePeriod, `UedaTypeLinearization.Normalization.ProperParametrization, `UedaTypeLinearization.Normalization.ProperPowerDisc, `UedaTypeLinearization.Normalization.PuncturedDiscQuotient, `UedaTypeLinearization.Normalization.RamifiedRoot, `UedaTypeLinearization.Normalization.RootLiftFunctions, `UedaTypeLinearization.Normalization.SurfaceDiscResolution, `UedaTypeLinearization.Normalization.SurfaceEquivalence, `UedaTypeLinearization.Normalization.SurfaceModel]
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless owned.contains env.header.moduleNames[idx]! do continue
    count := count + 1
    for ax in (← collectAxioms name) do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom: {name}, {ax}"
  unless count > 150 do throwError "Incomplete new declaration inventory: {count}"
  logInfo m!"ROUND83 AUDIT PASSED: {count} new declarations; finite convergent disc presentations; 4 endpoints; theorem 1.1 Cartan B alone; theorem 1.2 retains C12 and A04."
