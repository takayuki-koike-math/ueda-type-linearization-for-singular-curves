module
public import UedaTypeLinearization.ManuscriptPreparationFoundationsAssembly
import all UedaTypeLinearization.Background.UedaFromDerivedExponentials
import all UedaTypeLinearization.UedaEstimate.GlobalUedaEstimate
import all UedaTypeLinearization.UedaEstimate.CocycleMetricControl
public import Lean
public import Lean.Util.FoldConsts
public import Lean.Util.CollectAxioms
public import Lean.PrivateName

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let classicalInputs : Array Name := #[
    `Ueda.Background.CartanTheoremB,
    `Ueda.Background.PlaneHolomorphicAnalytic,
    `Ueda.Background.OkaSecondCoherence, 
    
     `Ueda.Background.CurveNormalizationOneDimensionalConsequences,
    `Ueda.Background.LojasiewiczCompactCurveTriangulation]
  let forbidden : Array Name := #[`Ueda.Background.PlaneWeierstrassPreparation, `Ueda.Background.RegularLocalFactoriality, `Ueda.Background.OrdinaryLineBundleClassification, `Ueda.Background.SurfaceFlatNeighborhoodExtension, `Ueda.Background.UnitaryPicardEuclideanPresentation, `Ueda.Background.FlatHomExponential, `Ueda.Background.CompactRiemannFlatMetric, `Ueda.Background.CompactCurveFlatMetric, `Ueda.Background.PolydiscSteinExtension, `Ueda.Background.OkaSecondIdealFiniteGeneration, `Ueda.Background.SurfacePointKrullDimensionTwo, `Ueda.Background.ReducedCurveLocalEquations, `Ueda.Background.SurfacePointNoetherian, `Ueda.Background.ReducedWeierstrassSimpleFibres, `Ueda.Background.ReducedCurveSingularLocus, `Ueda.Background.SurfaceMontel,
    `Ueda.Background.CompactReducedNormRigidity, `Ueda.Background.SmoothUniformUeda,
    `Ueda.Literature.ReferenceMetricUeda, `Ueda.Literature.UniformForMetric,
    `Ueda.FunctionCechCoercive, `Ueda.FunctionCechEstimate,
    `Ueda.Main.PreparedCover, `Ueda.Main.SmallDivisorControl,
    `Ueda.ScalarBoundedHolomorphicExtension, `Ueda.Geometry.NormalizedEstimateData,
    `Ueda.Main.HasFiniteFlatDefiningSystem, `Ueda.Main.HasFiniteRootUnityDefiningSystem,
    `Ueda.Main.DivisorDiscMap, `Ueda.Manuscript.InfiniteType,
    `Ueda.Manuscript.InfiniteTypeOfNormal, `Ueda.Formal.PicardComparisonIsTrivial]
  for target in forbidden do
    unless (env.find? target).isSome do throwError "Misspelled protected name: {target}"
  -- Inspect definitions and returned constructor fields transitively, not just
  -- a textual search of the outer Prop. External-library internals are not
  -- expanded; project theorem proof terms are not treated as premises.
  for start in classicalInputs do
    let some entry := env.find? start | throwError "Missing classical input: {start}"
    let .defnInfo d := entry | throwError "Expected transparent Prop definition: {start}"
    logInfo m!"CLASSICAL INPUT {start}: {d.value}"
    let mut pending : Array Name := #[start]
    let mut visited : NameSet := {}
    let mut count : Nat := 0
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      if visited.contains n then continue
      visited := visited.insert n
      let userName := privateToUserName n
      if forbidden.contains userName || (`Ueda.UedaEstimate).isPrefixOf userName then
        throwError "Analytic conclusion reachable from classical input {start}: {userName}"
      unless (`Ueda).isPrefixOf userName do continue
      count := count + 1
      let some info := env.find? n | throwError "Unresolved project dependency: {n}"
      let mut exprs := #[info.type]
      match info with
      | .defnInfo di => exprs := exprs.push di.value
      | .inductInfo ii => pending := pending ++ ii.ctors.toArray
      | .axiomInfo _ =>
        -- Imported private proof bodies may be hidden by Lean's module system.
        -- Use Lean's exported, kernel-derived axiom dependency metadata, rather
        -- than mistaking an opaque elaborator view for a newly assumed axiom.
        for ax in (← collectAxioms n) do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "Global project axiom reachable: {start}, {n}, {ax}"
      | _ => pure ()
      for e in exprs do
        pending := pending ++ e.getUsedConstants
      if count > 15000 then throwError "Unexpectedly large statement dependency traversal"
    logInfo m!"TRANSITIVE PREMISE AUDIT PASSED {start}: {count} project declarations inspected."
  logInfo "All 5 classical inputs passed the recursive definition/constructor scan."

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let carriers := #[`Ueda.Extension.PlanePreparation, `Ueda.Conormal.DefiningEquationAt,
    `Ueda.Extension.PrescribedRegularEquation, `Ueda.Geometry.NormalizedCurve,
    `Ueda.Geometry.ExponentialPullbackData, `Ueda.Flat.EuclideanClassMetric,
    `Ueda.Flat.NeighborhoodCocycleExtension, `Ueda.Ordinary.PicardTheory,
    `Ueda.Ordinary.FullEuclideanCover, `Ueda.Ordinary.EuclideanPicardMetric,
    `Ueda.Geometry.ReducedAnalyticFoundations, `Ueda.Topology.FiniteTriangulation]
  for name in carriers do
    let some (.inductInfo info) := env.find? name | throwError "Missing carrier: {name}"
    for ctor in info.ctors do
      let some ci := env.find? ctor | throwError "Missing constructor: {ctor}"
      logInfo m!"RETURNED DATA {name}: {ci.type}"
  let metric := `Ueda.Flat.EuclideanClassMetric
  let some si := getStructureInfo? env metric | throwError "Metric is not a structure"
  let expected : Array Name := #[`metric, `natural_topology, `compact, `topologicalGroup,
    `invariant, `dimension, `chart, `identity_mem, `chart_identity, `local_add, `local_distance]
  unless si.fieldNames == expected do
    throwError "Euclidean metric fields changed: {si.fieldNames}"
  for field in expected do
    let name := Name.str metric field.toString
    let some info := env.find? name | throwError "Missing metric field: {name}"
    logInfo m!"METRIC FIELD {name}: {info.type}"
  logInfo "Returned-data audit passed: 12 structures; exact 11-field metric inventory."

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  -- Independently recheck the final proof boundary. Only the two already
  -- registered geometric hypotheses may occur as Ueda inputs.
  for target in #[`Ueda.UedaEstimate.uniform_for_metric_of_classical_geometry, `Ueda.referenceMetricUeda_of_classical_geometry,
      `Ueda.smoothUniformUeda_of_classical_geometry] do
    let some info := env.find? target | throwError "Missing Ueda proof: {target}"
    let .thmInfo _ := info | throwError "Proof body unavailable: {target}"
    let mut ty := info.type
    let mut found : NameSet := {}
    while let .forallE _ dom body _ := ty do
      for n in dom.getUsedConstants do
        if (`Ueda.Background).isPrefixOf n then found := found.insert n
        if (`Ueda.Literature).isPrefixOf n then throwError "Literature premise remains: {target}, {n}"
      ty := body
    let allowed := #[`Ueda.Background.LojasiewiczCompactCurveTriangulation,
      `Ueda.Background.PlaneHolomorphicAnalytic]
    for name in found do
      unless allowed.contains name do throwError "Unexpected Ueda input: {target}, {name}"
    unless found.size == 2 do throwError "Expected A04 and C04 only: {target}"
    logInfo m!"UEDA PROOF BOUNDARY PASSED {target}: A04 and C04 only; C14 and C15 discharged."
  logInfo "Round79 classical-core audit completed. Semantic justification is recorded separately; syntax alone is not a proof of the classical facts."
