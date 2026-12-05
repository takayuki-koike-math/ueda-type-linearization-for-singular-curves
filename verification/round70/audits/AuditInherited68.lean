import UedaTypeLinearization.ManuscriptAnalyticFoundationsAssembly
import Lean
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

#print axioms Ueda.Extension.AnalyticCoefficientGerm.analyticCoefficientIntegrallyClosed
#print axioms Ueda.Background.reducedWeierstrassSimpleFibres_proved
#print axioms Ueda.Manuscript.theorem_1_1_analytic_foundations
#print axioms Ueda.Manuscript.theorem_1_1_analytic_foundations_arbitrary
#print axioms Ueda.Manuscript.theorem_1_2_analytic_foundations
#print axioms Ueda.Manuscript.theorem_1_2_analytic_foundations_arbitrary

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let c03 := `Ueda.Background.reducedWeierstrassSimpleFibres_proved
  let some (.thmInfo info) := env.find? c03 | throwError "Missing C03 proof"
  unless info.type == mkConst `Ueda.Background.ReducedWeierstrassSimpleFibres do
    throwError "C03 must have its original exact type and no external parameters: {info.type}"
  logInfo "EXACT C03 PROOF BOUNDARY PASSED: original ReducedWeierstrassSimpleFibres; no extra parameter."
  for name in #[`Ueda.Extension.AnalyticCoefficientGerm.exists_parameter_pow_mul_unit,
    `Ueda.Extension.AnalyticCoefficientGerm.analytic_germ_dvd_total,
    `Ueda.Extension.AnalyticCoefficientGerm.analyticCoefficientValuationRing,
    `Ueda.Extension.AnalyticCoefficientGerm.analyticCoefficientIntegrallyClosed,
    `Ueda.Extension.finiteCoefficientPolynomial_map,
    `Ueda.Extension.finiteCoefficientPolynomial_monic_degree,
    `Ueda.Extension.functionCoefficientPolynomial_resultant,
    `Ueda.Extension.AnalyticCoefficientGerm.finite_polynomial_germ_map,
    `Ueda.Extension.AnalyticCoefficientGerm.finite_polynomial_value_map,
    `Ueda.Extension.AnalyticCoefficientGerm.finite_polynomial_plane,
    `Ueda.Extension.AnalyticCoefficientGerm.finite_resultant_germ] do
    let some ci := env.find? name | throwError "Missing helper: {name}"
    let mut ty := ci.type
    while let .forallE _ dom body _ := ty do
      for n in dom.getUsedConstants do
        if (`Ueda.Background).isPrefixOf n || (`Ueda.Literature).isPrefixOf n || n == `IsIntegrallyClosed then
          throwError "Extra input in proved helper: {name}, {n}"
      ty := body
    logInfo m!"PROVED HELPER BOUNDARY {name}: {ci.type}"
  let record := `Ueda.Geometry.ClassicalAnalyticFoundations
  let some si := getStructureInfo? env record | throwError "Missing five-field record"
  unless si.fieldNames == #[`stein, `preparation, `analytic, `cartier, `pointDimension] do
    throwError "Wrong primitive input fields: {si.fieldNames}"
  logInfo "EXACT FIVE-FIELD RECORD PASSED: no simpleFibres or singularLocus constructor field."
  for name in #[`Ueda.Manuscript.theorem_1_1_analytic_foundations,
    `Ueda.Manuscript.theorem_1_1_analytic_foundations_arbitrary,
    `Ueda.Manuscript.theorem_1_2_analytic_foundations,
    `Ueda.Manuscript.theorem_1_2_analytic_foundations_arbitrary] do
    let some (.thmInfo ci) := env.find? name | throwError "Missing manuscript endpoint: {name}"
    let used := ci.type.getUsedConstants
    unless used.contains record do throwError "Five-field record missing: {name}"
    unless used.contains `Ueda.Background.CurveNormalizationOneDimensionalConsequences do
      throwError "Equivalent C12 formulation missing"
    for bad in #[`Ueda.Background.ReducedWeierstrassSimpleFibres,
      `Ueda.Background.ReducedCurveSingularLocus, `Ueda.Background.SurfaceMontel,
      `Ueda.Background.CompactReducedNormRigidity, `Ueda.Background.RegularCurveGeneratorDerivative,
      `Ueda.Background.ReducedCurveGeneratorsReduced, `Ueda.Geometry.ClassicalLocalFoundations,
      `Ueda.Geometry.ClassicalCoverFoundations, `Ueda.Geometry.ClassicalCoverFacts,
      `IsIntegrallyClosed, `Ueda.Literature.ReferenceMetricUeda] do
      if used.contains bad then throwError "Old or new independent premise remains: {name}, {bad}"
    logInfo m!"C03-FREE MANUSCRIPT ENDPOINT {name}: {ci.type}"
  let owned : Array Name := #[`UedaTypeLinearization.Background.AnalyticGermIntegralClosure,
    `UedaTypeLinearization.Background.FiniteCoefficientPolynomial,
    `UedaTypeLinearization.Background.CoefficientResultantGerms,
    `UedaTypeLinearization.Background.ReducedWeierstrassDerived,
    `UedaTypeLinearization.Background.ClassicalAnalyticFoundations,
    `UedaTypeLinearization.ManuscriptAnalyticFoundationsAssembly]
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless owned.contains env.header.moduleNames[idx]! do continue
    count := count + 1
    for ax in (← collectAxioms name) do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom: {name}, {ax}"
  if count < 20 then throwError "Incomplete inventory: {count}"
  logInfo m!"ROUND68 AUDIT PASSED: {count} new declarations; exact C03 proof; 5 input fields; 4 manuscript endpoints."
