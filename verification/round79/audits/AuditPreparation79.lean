import UedaTypeLinearization.ManuscriptPreparationFoundationsAssembly
import UedaTypeLinearization.Preparation.AnalyticPlaneFactorial
import UedaTypeLinearization.Preparation.BoundedHolomorphic
import UedaTypeLinearization.Preparation.BoundedTaylorDivision
import UedaTypeLinearization.Preparation.CompactShrinking
import UedaTypeLinearization.Preparation.ContractingDomain
import UedaTypeLinearization.Preparation.DistinguishedDivisibility
import UedaTypeLinearization.Preparation.DistinguishedDivision
import UedaTypeLinearization.Preparation.DistinguishedPrime
import UedaTypeLinearization.Preparation.DivisionUniqueness
import UedaTypeLinearization.Preparation.FixedPointDivision
import UedaTypeLinearization.Preparation.GermPreparation
import UedaTypeLinearization.Preparation.NormalizedDivision
import UedaTypeLinearization.Preparation.ParametricSlope
import UedaTypeLinearization.Preparation.PlanePreparationDerived
import UedaTypeLinearization.Preparation.PolynomialRepresentatives
import UedaTypeLinearization.Preparation.PolynomialSlopes
import UedaTypeLinearization.Preparation.PreparedAssociation
import UedaTypeLinearization.Preparation.ReducedAnalyticFoundations
import UedaTypeLinearization.Preparation.RegularDirection
import UedaTypeLinearization.Preparation.SlopeAlgebra
import UedaTypeLinearization.Preparation.SurfaceFactorial
import Lean
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

example : Ueda.Background.PlaneHolomorphicAnalytic → Ueda.Background.PlaneWeierstrassPreparation :=
  Ueda.Background.planeWeierstrassPreparation_proved
example : Ueda.Background.PlaneHolomorphicAnalytic →
    UniqueFactorizationMonoid Ueda.Extension.AnalyticPlaneGerm :=
  Ueda.Extension.AnalyticPlaneGerm.analyticPlane_uniqueFactorization

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some (.thmInfo ci) := env.find? `Ueda.Background.planeWeierstrassPreparation_proved
    | throwError "Missing proved original C02"
  let .forallE _ dom cod _ := ci.type | throwError "Unexpected C02 proof type"
  unless dom.getAppFn.constName? == some `Ueda.Background.PlaneHolomorphicAnalytic &&
      cod.getAppFn.constName? == some `Ueda.Background.PlaneWeierstrassPreparation do
    throwError "Original C02 boundary changed: {ci.type}"
  logInfo m!"EXACT C02 DERIVATION BOUNDARY: {ci.type}; C04 only."
  let some si := getStructureInfo? env `Ueda.Geometry.ReducedAnalyticFoundations
    | throwError "Missing reduced foundation structure"
  unless si.fieldNames == #[`cartanB, `okaSecond, `analytic] do
    throwError "Unexpected foundation fields: {si.fieldNames}"
  let some ctor := env.find? `Ueda.Geometry.ReducedAnalyticFoundations.mk
    | throwError "Missing foundation constructor"
  logInfo m!"LOCAL THREE INPUTS: {ctor.type}"
  for name in #[`Ueda.Manuscript.theorem_1_1_preparation_foundations,
      `Ueda.Manuscript.theorem_1_1_preparation_foundations_arbitrary,
      `Ueda.Manuscript.theorem_1_2_preparation_foundations,
      `Ueda.Manuscript.theorem_1_2_preparation_foundations_arbitrary] do
    let some (.thmInfo c) := env.find? name | throwError "Missing endpoint: {name}"
    for bad in #[`Ueda.Background.PlaneWeierstrassPreparation,
        `Ueda.Background.RegularLocalFactoriality, `Ueda.Geometry.CartanOkaFoundations,
        `Ueda.Geometry.NamedAnalyticFoundations,
        `Ueda.Background.OrdinaryLineBundleClassification,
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
    unless c.type.getUsedConstants.contains `Ueda.Geometry.ReducedAnalyticFoundations do
      throwError "Reduced input profile not used: {name}"
    logInfo m!"MANUSCRIPT ENDPOINT PASSED {name}: {c.type}"
  let owned : Array Name := #[`UedaTypeLinearization.ManuscriptPreparationFoundationsAssembly,
    `UedaTypeLinearization.Preparation.AnalyticPlaneFactorial,
    `UedaTypeLinearization.Preparation.BoundedHolomorphic,
    `UedaTypeLinearization.Preparation.BoundedTaylorDivision,
    `UedaTypeLinearization.Preparation.CompactShrinking,
    `UedaTypeLinearization.Preparation.ContractingDomain,
    `UedaTypeLinearization.Preparation.DistinguishedDivisibility,
    `UedaTypeLinearization.Preparation.DistinguishedDivision,
    `UedaTypeLinearization.Preparation.DistinguishedPrime,
    `UedaTypeLinearization.Preparation.DivisionUniqueness,
    `UedaTypeLinearization.Preparation.FixedPointDivision,
    `UedaTypeLinearization.Preparation.GermPreparation,
    `UedaTypeLinearization.Preparation.NormalizedDivision,
    `UedaTypeLinearization.Preparation.ParametricSlope,
    `UedaTypeLinearization.Preparation.PlanePreparationDerived,
    `UedaTypeLinearization.Preparation.PolynomialRepresentatives,
    `UedaTypeLinearization.Preparation.PolynomialSlopes,
    `UedaTypeLinearization.Preparation.PreparedAssociation,
    `UedaTypeLinearization.Preparation.ReducedAnalyticFoundations,
    `UedaTypeLinearization.Preparation.RegularDirection,
    `UedaTypeLinearization.Preparation.SlopeAlgebra,
    `UedaTypeLinearization.Preparation.SurfaceFactorial]
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless owned.contains env.header.moduleNames[idx]! do continue
    count := count + 1
    for ax in (← collectAxioms name) do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected global axiom: {name}, {ax}"
  if count < 100 then throwError "Incomplete new declaration inventory"
  logInfo m!"ROUND79 AUDIT PASSED: {count} new declarations; original C02 and actual analytic UFD derived from C04; 4 manuscript endpoints."
