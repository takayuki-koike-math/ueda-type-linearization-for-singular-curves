module
public import UedaTypeLinearization.ManuscriptUedaAssembly
import all UedaTypeLinearization.UedaEstimate.GlobalUedaEstimate
import all UedaTypeLinearization.UedaEstimate.CocycleMetricControl
import all UedaTypeLinearization.ManuscriptUedaAssembly
public import Lean
public import Lean.PrivateName

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let required : Array Name := #[
    `UedaNext.disc_oscillation_quarter,
    `UedaNext.phase_overlap_bound,
    `Ueda.Flat.transitionSmall_pow,
    `Ueda.Flat.small_transitions_in_chart,
    `Ueda.Flat.transition_distance_bound,
    `Ueda.Flat.gauge_transition_distance_bound,
    `Ueda.Flat.refinement_distance_lower,
    `Ueda.UedaEstimate.exists_quarterDiscCover,
    `Ueda.UedaEstimate.finite_cover_deficit_constant,
    `Ueda.UedaEstimate.cochain_sup,
    `Ueda.UedaEstimate.QuarterDiscCover.normalized_deficit,
    `Ueda.UedaEstimate.QuarterDiscCover.normalized_phase_gauge,
    `Ueda.UedaEstimate.normalized_distance_estimate,
    `Ueda.UedaEstimate.uniform_for_metric,
    `Ueda.referenceMetricUeda_proved,
    `Ueda.smoothUniformUeda_proved,
    `Ueda.Manuscript.theorem_1_1_intrinsic,
    `Ueda.Manuscript.theorem_1_2_classical,
    `Ueda.Manuscript.theorem_1_2_classical_arbitrary]
  let mut count : Nat := 0
  let mut seen : Array Name := #[]
  for (name, _) in env.constants.toList do
    let userName := Lean.privateToUserName name
    if #[`Ueda, `UedaNext, `Theorem38, `SiegelMajorant].any (fun root => root.isPrefixOf userName) then
      count := count + 1
      seen := seen.push userName
      for ax in (← Lean.collectAxioms name) do
        unless allowed.contains ax do throwError "Unexpected axiom dependency: {name} uses {ax}"
  for target in required do
    unless seen.contains target do throwError "Missing Round61 target: {target}"
  if count ≤ 8771 then throwError "New declarations were not included"
  logInfo m!"Round61 project audit passed: {count} declarations; {required.size} required targets."
  logInfo "Allowed axioms only: propext, Classical.choice, Quot.sound."

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowedBackground := #[`Ueda.Background.CompactRiemannFlatMetric,
    `Ueda.Background.FlatHomExponential]
  for target in #[`Ueda.Flat.transition_distance_bound, `Ueda.UedaEstimate.normalized_distance_estimate,
      `Ueda.UedaEstimate.uniform_for_metric, `Ueda.referenceMetricUeda_proved,
      `Ueda.smoothUniformUeda_proved] do
    let some info := env.find? target | throwError "Missing proved Ueda target: {target}"
    let .thmInfo _ := info | throwError "Expected kernel-checked theorem body: {target}"
    let mut ty := info.type
    while let .forallE name dom body _ := ty do
      if let some bad := dom.find? (fun e => match e with
          | .const n _ => (`Ueda.Literature).isPrefixOf n ||
              ((`Ueda.Background).isPrefixOf n && !allowedBackground.contains n)
          | _ => false) then
        throwError "Unexpected external input: {target}, {name}, {bad}"
      ty := body
    logInfo m!"Ueda discharge signature passed: {target}; only existing qualitative metric/Lie premises."

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let forbidden := #[`Ueda.Literature.ReferenceMetricUeda, `Ueda.Literature.UniformForMetric,
    `Ueda.Background.SmoothUniformUeda, `Ueda.Background.CompactUnitaryCochainContinuity,
    `Ueda.Main.PreparedCover, `Ueda.Main.SmallDivisorControl, `Ueda.Conormal.Frame,
    `Ueda.Conormal.CenterFlatFraming, `Ueda.Conormal.UnitarySheafPresentation,
    `Ueda.Geometry.NormalizedEstimateData, `Ueda.Flat.EuclideanClassMetric,
    `Ueda.FunctionCechCoercive, `Ueda.UedaEstimate.DeficitTransfer,
    `Ueda.UedaEstimate.QuarterDiscCover]
  for target in #[`Ueda.Manuscript.theorem_1_1_intrinsic,
      `Ueda.Manuscript.theorem_1_2_classical, `Ueda.Manuscript.theorem_1_2_classical_arbitrary] do
    let some info := env.find? target | throwError "Missing final theorem: {target}"
    for bad in forbidden do
      if (info.type.find? (fun e => e.isConstOf bad)).isSome then
        throwError "Forbidden input or conclusion in final statement: {target}, {bad}"
    if (info.type.find? (fun e => e.isConstOf `Ueda.Manuscript.InfiniteType ||
        e.isConstOf `Ueda.Manuscript.InfiniteTypeOfNormal)).isNone then
      throwError "Intrinsic formal condition missing: {target}"
    if target == `Ueda.Manuscript.theorem_1_2_classical then
      if (info.type.find? (fun e => e.isConstOf `Ueda.Ordinary.ExtensionOf)).isSome then
        throwError "Choice-free endpoint asks for a chosen extension"
    logInfo m!"Final manuscript signature passed without LIT-001 or BG-019: {target}."

#print axioms Ueda.Flat.transition_distance_bound
#print axioms Ueda.UedaEstimate.uniform_for_metric
#print axioms Ueda.Manuscript.theorem_1_2_classical
#print axioms Ueda.Manuscript.theorem_1_2_classical_arbitrary
