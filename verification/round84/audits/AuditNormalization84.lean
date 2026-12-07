module
import all UedaTypeLinearization.ManuscriptNormalizationFoundationsAssembly
import all UedaTypeLinearization.Normalization.BranchImages
import all UedaTypeLinearization.Normalization.BranchOverlaps
import all UedaTypeLinearization.Normalization.BranchTopology
import all UedaTypeLinearization.Normalization.BranchZeroSet
import all UedaTypeLinearization.Normalization.ContinuousRoots
import all UedaTypeLinearization.Normalization.DistinctBranches
import all UedaTypeLinearization.Normalization.GlobalBranchSet
import all UedaTypeLinearization.Normalization.GlobalBranchTopology
import all UedaTypeLinearization.Normalization.GlobalCharts
import all UedaTypeLinearization.Normalization.GlobalProper
import all UedaTypeLinearization.Normalization.GlobalRiemann
import all UedaTypeLinearization.Normalization.OrbitEquation
import all UedaTypeLinearization.Normalization.PeriodicDescent
import all UedaTypeLinearization.Normalization.PrimeBranch
import all UedaTypeLinearization.Normalization.ProvedNormalization
import all UedaTypeLinearization.Normalization.RegularOffCenter
import all UedaTypeLinearization.Normalization.RootProducts
import all UedaTypeLinearization.Normalization.SurfaceBranches
import all UedaTypeLinearization.Normalization.TransversePrime
import Lean
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
open scoped Manifold ContDiff
example (X : Type) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] :
    Ueda.Background.ReducedCurveNormalization X :=
  Ueda.Background.reducedCurveNormalization_proved X
example (X : Type) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] :
    Ueda.Background.CurveNormalizationOneDimensionalConsequences X :=
  Ueda.Background.curveNormalizationOneDimensionalConsequences_proved X
example (X : Type) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] (C : Set X)
    (hC : Ueda.Geometry.ReducedAnalyticCurve C) :
    (Ueda.Normalization.normalizedCurve C hC).Source = Ueda.Normalization.BranchSource C hC := rfl

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some si := getStructureInfo? env `Ueda.Geometry.SurfaceCartanCore
    | throwError "Missing Cartan core"
  unless si.fieldNames == #[`cartanB] do throwError "Cartan core changed"
  let some ni := getStructureInfo? env `Ueda.Geometry.NormalizedCurve
    | throwError "Missing exact C12 carrier"
  unless ni.fieldNames == #[`Source, `topology, `charted, `manifold, `hausdorff,
      `map, `holomorphic, `proper, `surjective, `finite_fibres, `one_branch] do
    throwError "C12 contract changed: {ni.fieldNames}"
  for name in #[`Ueda.Manuscript.theorem_1_1_normalization_foundations,
      `Ueda.Manuscript.theorem_1_1_normalization_foundations_arbitrary,
      `Ueda.Manuscript.theorem_1_2_normalization_foundations,
      `Ueda.Manuscript.theorem_1_2_normalization_foundations_arbitrary] do
    let some (.thmInfo c) := env.find? name | throwError "Missing endpoint: {name}"
    unless c.type.getUsedConstants.contains `Ueda.Geometry.SurfaceCartanCore do
      throwError "Expected one-field Cartan core: {name}"
    unless c.type.getUsedConstants.contains `Ueda.OrdinaryGluing.ordinaryPicardTheory do
      throwError "Constructed ordinary Picard model missing: {name}"
    let isTorsion := name.toString.startsWith "Ueda.Manuscript.theorem_1_1_"
    if c.type.getUsedConstants.contains `Ueda.Background.LojasiewiczCompactCurveTriangulation == isTorsion then
      throwError "Incorrect triangulation boundary: {name}"
    for bad in #[`Ueda.Background.ReducedCurveNormalization,
        `Ueda.Background.CurveNormalizationOneDimensionalConsequences,
        `Ueda.Geometry.NormalizedCurve, `Ueda.Geometry.FiniteRiemannNormalization,
        `Ueda.Background.OkaSecondCoherence, `Ueda.Geometry.SurfaceOkaCore,
        `Ueda.Background.ReducedCurveLocalEquations, `Ueda.Background.PlaneHolomorphicAnalytic,
        `Ueda.Background.PlaneWeierstrassPreparation, `Ueda.Background.RegularLocalFactoriality,
        `Ueda.Background.OrdinaryLineBundleClassification, `Ueda.Background.SurfaceFlatNeighborhoodExtension,
        `Ueda.Background.UnitaryPicardEuclideanPresentation, `Ueda.Background.CompactCurveFlatMetric,
        `Ueda.Background.CompactRiemannFlatMetric, `Ueda.Background.FlatHomExponential,
        `Ueda.Background.CompactReducedNormRigidity, `Ueda.Literature.ReferenceMetricUeda] do
      if c.type.getUsedConstants.contains bad then throwError "Old independent input: {name}, {bad}"
    logInfo m!"ROUND84 MANUSCRIPT ENDPOINT PASSED {name}: {c.type}"
  let owned : Array Name := #[`UedaTypeLinearization.ManuscriptNormalizationFoundationsAssembly, `UedaTypeLinearization.Normalization.BranchImages, `UedaTypeLinearization.Normalization.BranchOverlaps, `UedaTypeLinearization.Normalization.BranchTopology, `UedaTypeLinearization.Normalization.BranchZeroSet, `UedaTypeLinearization.Normalization.ContinuousRoots, `UedaTypeLinearization.Normalization.DistinctBranches, `UedaTypeLinearization.Normalization.GlobalBranchSet, `UedaTypeLinearization.Normalization.GlobalBranchTopology, `UedaTypeLinearization.Normalization.GlobalCharts, `UedaTypeLinearization.Normalization.GlobalProper, `UedaTypeLinearization.Normalization.GlobalRiemann, `UedaTypeLinearization.Normalization.OrbitEquation, `UedaTypeLinearization.Normalization.PeriodicDescent, `UedaTypeLinearization.Normalization.PrimeBranch, `UedaTypeLinearization.Normalization.ProvedNormalization, `UedaTypeLinearization.Normalization.RegularOffCenter, `UedaTypeLinearization.Normalization.RootProducts, `UedaTypeLinearization.Normalization.SurfaceBranches, `UedaTypeLinearization.Normalization.TransversePrime]
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless owned.contains env.header.moduleNames[idx]! do continue
    count := count + 1
    for ax in (← collectAxioms name) do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom: {name}, {ax}"
  unless count > 150 do throwError "Incomplete declaration inventory: {count}"
  logInfo m!"ROUND84 AUDIT PASSED: {count} new declarations; exact C12 proved; 4 endpoints; theorem 1.1 A03 only; theorem 1.2 A03 and A04 only."
