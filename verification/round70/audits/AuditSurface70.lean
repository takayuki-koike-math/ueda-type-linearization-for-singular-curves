import UedaTypeLinearization.ManuscriptNoetherianFoundationsAssembly
import Lean
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

#print axioms Ueda.Background.surfacePointNoetherian_proved
#print axioms Ueda.surface_quotient_polynomial_presentation
#print axioms Ueda.Manuscript.theorem_1_1_noetherian_foundations
#print axioms Ueda.Manuscript.theorem_1_2_noetherian_foundations_arbitrary

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for name in #[`Ueda.Extension.prepared_polynomial_divides_every_germ,
    `Ueda.Extension.AnalyticPlaneGerm.polynomial_division_after_preparation,
    `Ueda.Extension.AnalyticPlaneGerm.analyticPlane_noetherian,
    `Ueda.analyticPlaneToSurface_surjective,
    `Ueda.surface_quotient_polynomial_presentation,
    `Ueda.Background.surfacePointNoetherian_proved] do
    let some ci := env.find? name | throwError "Missing derived theorem: {name}"
    let mut ty := ci.type
    let mut backgrounds : Array Name := #[]
    while let .forallE _ dom body _ := ty do
      for n in dom.getUsedConstants do
        if (`Ueda.Background).isPrefixOf n || (`Ueda.Literature).isPrefixOf n then
          unless #[`Ueda.Background.PlaneWeierstrassPreparation,
            `Ueda.Background.PlaneHolomorphicAnalytic].contains n do
            throwError "Unexpected primitive premise: {name}, {n}"
          if !backgrounds.contains n then backgrounds := backgrounds.push n
        if n == `IsNoetherianRing || n == `IsIntegrallyClosed || n == `UniqueFactorizationMonoid then
          throwError "Unproved ring premise: {name}, {n}"
      ty := body
    if name == `Ueda.Background.surfacePointNoetherian_proved then
      unless backgrounds.size == 2 && ty.getUsedConstants.contains `Ueda.Background.SurfacePointNoetherian do
        throwError "C05 must conclude its original definition from exactly C02 C04"
    logInfo m!"DERIVED THEOREM BOUNDARY {name}, backgrounds={backgrounds}: {ci.type}"
  let c05 := `Ueda.Background.surfacePointNoetherian_proved
  let some ci := env.find? c05 | throwError "Missing C05"
  logInfo "C05 DERIVED FROM EXACTLY C02 C04; original surface point ring definition retained."
  for name in #[`Ueda.Manuscript.theorem_1_1_noetherian_foundations,
    `Ueda.Manuscript.theorem_1_1_noetherian_foundations_arbitrary,
    `Ueda.Manuscript.theorem_1_2_noetherian_foundations,
    `Ueda.Manuscript.theorem_1_2_noetherian_foundations_arbitrary] do
    let some (.thmInfo info) := env.find? name | throwError "Missing manuscript theorem: {name}"
    let used := info.type.getUsedConstants
    unless used.contains `Ueda.Geometry.ClassicalAnalyticFoundations do
      throwError "Expected five-field local background record"
    for bad in #[`Ueda.Background.SurfacePointNoetherian, `IsNoetherianRing,
      `Ueda.Background.ReducedWeierstrassSimpleFibres, `Ueda.Background.SurfaceMontel,
      `Ueda.Background.ReducedCurveSingularLocus, `Ueda.Literature.ReferenceMetricUeda] do
      if used.contains bad then throwError "Discharged input remains: {name}, {bad}"
    logInfo m!"C05-FREE MANUSCRIPT ENDPOINT {name}: {info.type}"
  let owned : Array Name := #[`UedaTypeLinearization.Background.AnalyticPlaneGerms,
    `UedaTypeLinearization.Background.PreparedGermDivision,
    `UedaTypeLinearization.Background.AnalyticPlaneNoetherian,
    `UedaTypeLinearization.Background.SurfaceGermNoetherian,
    `UedaTypeLinearization.ManuscriptNoetherianFoundationsAssembly]
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless owned.contains env.header.moduleNames[idx]! do continue
    count := count + 1
    for ax in (← collectAxioms name) do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom: {name}, {ax}"
  if count < 20 then throwError "Incomplete declaration inventory: {count}"
  logInfo m!"ROUND70 AUDIT PASSED: {count} new declarations; C05 derived; 4 C05-free manuscript endpoints."
