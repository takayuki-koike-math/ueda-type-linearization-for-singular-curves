import UedaTypeLinearization.ManuscriptLineBundleFoundationsAssembly
import UedaTypeLinearization.OrdinaryGluing.BasisTransitions
import UedaTypeLinearization.OrdinaryGluing.CohomologyRefinement
import UedaTypeLinearization.OrdinaryGluing.CohomologySheaves
import UedaTypeLinearization.OrdinaryGluing.DescentIsoUnits
import UedaTypeLinearization.OrdinaryGluing.DescentLocalFrames
import UedaTypeLinearization.OrdinaryGluing.DescentModules
import UedaTypeLinearization.OrdinaryGluing.DescentRestriction
import UedaTypeLinearization.OrdinaryGluing.DescentSheaf
import UedaTypeLinearization.OrdinaryGluing.FlatClasses
import UedaTypeLinearization.OrdinaryGluing.FramedSheafDescent
import UedaTypeLinearization.OrdinaryGluing.GaugeInverse
import UedaTypeLinearization.OrdinaryGluing.GaugeIsomorphisms
import UedaTypeLinearization.OrdinaryGluing.GeneralLineClassification
import UedaTypeLinearization.OrdinaryGluing.GlobalCechClassification
import UedaTypeLinearization.OrdinaryGluing.GlobalGroupCovers
import UedaTypeLinearization.OrdinaryGluing.GlobalPicardGroup
import UedaTypeLinearization.OrdinaryGluing.LocallyConstantUnits
import UedaTypeLinearization.OrdinaryGluing.LocalSheafFrames
import UedaTypeLinearization.OrdinaryGluing.PicardConstruction
import UedaTypeLinearization.OrdinaryGluing.PicardTensorClasses
import UedaTypeLinearization.OrdinaryGluing.QuotientGauge
import UedaTypeLinearization.OrdinaryGluing.RefinementSections
import UedaTypeLinearization.OrdinaryGluing.RefinementSheaf
import UedaTypeLinearization.OrdinaryGluing.ScalarGluing
import UedaTypeLinearization.OrdinaryGluing.TensorSections
import UedaTypeLinearization.OrdinaryGluing.TensorUniversal
import UedaTypeLinearization.OrdinaryGluing.UnitaryPresentations
import UedaTypeLinearization.OrdinaryGluing.UnitCohomology
import Lean
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

open scoped Manifold ContDiff in
example : ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X],
    Ueda.Background.OrdinaryLineBundleClassification X :=
  Ueda.Background.ordinaryLineBundleClassification

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some (.thmInfo ci) := env.find? `Ueda.Background.ordinaryLineBundleClassification
    | throwError "Missing proved C17"
  let mut ty := ci.type
  while let .forallE _ dom body _ := ty do
    for n in dom.getUsedConstants do
      if (`Ueda.Background).isPrefixOf n || (`Ueda.Literature).isPrefixOf n then
        throwError "Background premise in C17 derivation: {n}"
    ty := body
  unless ty.getAppFn.constName? == some `Ueda.Background.OrdinaryLineBundleClassification do
    throwError "Original C17 conclusion changed"
  logInfo m!"EXACT C17 DERIVATION BOUNDARY: {ci.type}; no background inputs."
  for name in #[`Ueda.Manuscript.theorem_1_1_line_bundle_foundations,
      `Ueda.Manuscript.theorem_1_1_line_bundle_foundations_arbitrary,
      `Ueda.Manuscript.theorem_1_2_line_bundle_foundations,
      `Ueda.Manuscript.theorem_1_2_line_bundle_foundations_arbitrary] do
    let some (.thmInfo c) := env.find? name | throwError "Missing endpoint: {name}"
    for bad in #[`Ueda.Background.OrdinaryLineBundleClassification,
        `Ueda.Background.SurfaceFlatNeighborhoodExtension,
        `Ueda.Background.UnitaryPicardEuclideanPresentation,
        `Ueda.Background.FlatHomExponential, `Ueda.Background.CompactRiemannFlatMetric,
        `Ueda.Background.CompactCurveFlatMetric, `Ueda.Literature.ReferenceMetricUeda] do
      if c.type.getUsedConstants.contains bad then throwError "Discharged input returned: {name}, {bad}"
    let mut target := c.type
    while let .forallE _ dom body _ := target do
      if dom.getAppFn.constName? == some `Ueda.Ordinary.PicardTheory then
        throwError "External Picard model still required: {name}"
      target := body
    unless c.type.getUsedConstants.contains `Ueda.OrdinaryGluing.ordinaryPicardTheory do
      throwError "Constructed ordinary Picard model not used: {name}"
    logInfo m!"MANUSCRIPT ENDPOINT PASSED {name}: {c.type}"
  let owned : Array Name := #[`UedaTypeLinearization.ManuscriptLineBundleFoundationsAssembly,
    `UedaTypeLinearization.OrdinaryGluing.BasisTransitions,
    `UedaTypeLinearization.OrdinaryGluing.CohomologyRefinement,
    `UedaTypeLinearization.OrdinaryGluing.CohomologySheaves,
    `UedaTypeLinearization.OrdinaryGluing.DescentIsoUnits,
    `UedaTypeLinearization.OrdinaryGluing.DescentLocalFrames,
    `UedaTypeLinearization.OrdinaryGluing.DescentModules,
    `UedaTypeLinearization.OrdinaryGluing.DescentRestriction,
    `UedaTypeLinearization.OrdinaryGluing.DescentSheaf,
    `UedaTypeLinearization.OrdinaryGluing.FlatClasses,
    `UedaTypeLinearization.OrdinaryGluing.FramedSheafDescent,
    `UedaTypeLinearization.OrdinaryGluing.GaugeInverse,
    `UedaTypeLinearization.OrdinaryGluing.GaugeIsomorphisms,
    `UedaTypeLinearization.OrdinaryGluing.GeneralLineClassification,
    `UedaTypeLinearization.OrdinaryGluing.GlobalCechClassification,
    `UedaTypeLinearization.OrdinaryGluing.GlobalGroupCovers,
    `UedaTypeLinearization.OrdinaryGluing.GlobalPicardGroup,
    `UedaTypeLinearization.OrdinaryGluing.LocallyConstantUnits,
    `UedaTypeLinearization.OrdinaryGluing.LocalSheafFrames,
    `UedaTypeLinearization.OrdinaryGluing.PicardConstruction,
    `UedaTypeLinearization.OrdinaryGluing.PicardTensorClasses,
    `UedaTypeLinearization.OrdinaryGluing.QuotientGauge,
    `UedaTypeLinearization.OrdinaryGluing.RefinementSections,
    `UedaTypeLinearization.OrdinaryGluing.RefinementSheaf,
    `UedaTypeLinearization.OrdinaryGluing.ScalarGluing,
    `UedaTypeLinearization.OrdinaryGluing.TensorSections,
    `UedaTypeLinearization.OrdinaryGluing.TensorUniversal,
    `UedaTypeLinearization.OrdinaryGluing.UnitaryPresentations,
    `UedaTypeLinearization.OrdinaryGluing.UnitCohomology]
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless owned.contains env.header.moduleNames[idx]! do continue
    count := count + 1
    for ax in (← collectAxioms name) do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected global axiom: {name}, {ax}"
  if count < 200 then throwError "Incomplete new declaration inventory"
  logInfo m!"ROUND78 AUDIT PASSED: {count} new declarations; original C17 derived without background inputs; 4 canonical manuscript endpoints."
