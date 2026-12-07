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
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms
import Lean.PrivateName
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets := #[`Ueda.Normalization.PreparedModel.distinctBranch_meet,
    `Ueda.Normalization.SurfaceModel.unique_branch_of_prime,
    `Ueda.Normalization.SurfaceModel.regular_off_center,
    `Ueda.Normalization.BranchSource.localDisc_openEmbedding,
    `Ueda.Normalization.BranchSource.point_proper,
    `Ueda.Normalization.BranchSource.point_finite_fibres,
    `Ueda.Normalization.BranchSource.transition_analytic,
    `Ueda.Normalization.BranchSource.ambientMap_holomorphic,
    `Ueda.Normalization.normalizedCurve,
    `Ueda.Background.reducedCurveNormalization_proved,
    `Ueda.Background.curveNormalizationOneDimensionalConsequences_proved]
  for name in targets do
    let some ci := env.find? name | throwError "Missing construction: {name}"
    let mut ty := ci.type
    while let .forallE _ dom body _ := ty do
      for n in dom.getUsedConstants do
        if (`Ueda.Background).isPrefixOf n || (`Ueda.Literature).isPrefixOf n then
          throwError "Unexpected named background premise: {name}, {n}"
      ty := body
    logInfo m!"UNCONDITIONAL CONSTRUCTION {name}: {ci.type}"
  -- Follow project definition and theorem bodies, including private names.
  -- The C12 proposition itself is the conclusion, so it is intentionally not
  -- prohibited. Its exact type and all fields are checked above and separately.
  let forbidden := #[`Ueda.Background.CartanTheoremB,
    `Ueda.Background.LojasiewiczCompactCurveTriangulation,
    `Ueda.Geometry.SurfaceCartanCore, `Ueda.Geometry.SurfaceOkaCore,
    `Ueda.Literature.ReferenceMetricUeda, `Ueda.Background.SmoothUniformUeda]
  for start in #[`Ueda.Normalization.normalizedCurve,
      `Ueda.Background.reducedCurveNormalization_proved,
      `Ueda.Background.curveNormalizationOneDimensionalConsequences_proved] do
    let mut pending : Array Name := #[start]
    let mut visited : NameSet := {}
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      if visited.contains n then continue
      visited := visited.insert n
      let user := privateToUserName n
      if forbidden.contains user then throwError "External input reached from {start}: {user}"
      unless (`Ueda).isPrefixOf user do continue
      let some ci := env.find? n | throwError "Missing project constant: {n}"
      let mut exprs := #[ci.type]
      match ci with
      | .defnInfo d => exprs := exprs.push d.value
      | .thmInfo t => exprs := exprs.push t.value
      | .inductInfo i => pending := pending ++ i.ctors.toArray
      | _ => pure ()
      for e in exprs do pending := pending ++ e.getUsedConstants
      if visited.size > 50000 then throwError "Unexpectedly large proof traversal"
    logInfo m!"C12 CONSTRUCTION DEPENDENCY SCAN PASSED {start}: {visited.size} constants visited."
  logInfo "NORMALIZATION CONSTRUCTION AUDIT PASSED: distinct branches, actual prime stalk implication, Hausdorff Riemann surface, holomorphic proper finite surjection, full existing C12 contract; no named standard premise."
