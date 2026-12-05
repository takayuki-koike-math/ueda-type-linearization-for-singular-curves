module
public import UedaTypeLinearization.ManuscriptReleaseAssembly
import all UedaTypeLinearization.Topology.CompactCochainContinuityProof
public import Lean
public import Lean.PrivateName

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let required : Array Name := #[
    `Ueda.Flat.center_gauge_neighborhood,
    `Ueda.Flat.trivialNear_of_center_trivial,
    `Ueda.compactUnitaryCochainContinuity,
    `Ueda.Literature.sameClass_distance_lower,
    `Ueda.Literature.uniformForMetric_transfer,
    `Ueda.Literature.smoothUniformUeda_of_reference,
    `Ueda.Ordinary.extension_germ_independent_proved,
    `Ueda.Manuscript.constructed_extension_germ_comparison_proved,
    `Ueda.Manuscript.theorem_1_2_reference,
    `Ueda.Manuscript.theorem_1_2_reference_arbitrary,
    `Ueda.Geometry.recoveredCenterFraming,
    `Ueda.Geometry.constructed_normal_extension_class,
    `Ueda.Geometry.constructed_extension_matches_arbitrary,
    `Ueda.Manuscript.theorem_1_1,
    `Ueda.Manuscript.theorem_1_2,
    `Ueda.Manuscript.InfiniteTypeOfNormal,
    `Ueda.Manuscript.exists_normal_extension,
    `Ueda.Manuscript.infiniteTypeOfNormal_iff_arbitrary,
    `Ueda.Manuscript.constructed_extension_germ_comparison,
    `Ueda.Manuscript.theorem_1_1_intrinsic,
    `Ueda.Manuscript.theorem_1_2_intrinsic,
    `Ueda.Formal.flat_transition_jet_is_ambient_germ,
    `Ueda.Manuscript.comparison_is_tensor]
  let mut count : Nat := 0
  let mut seen : Array Name := #[]
  for (name, _) in env.constants.toList do
    let userName := Lean.privateToUserName name
    if #[`Ueda, `Theorem38, `SiegelMajorant].any (fun root => root.isPrefixOf userName) then
      count := count + 1
      seen := seen.push userName
      for ax in (← Lean.collectAxioms name) do
        unless allowed.contains ax do throwError "Unexpected axiom dependency: {name} uses {ax}"
  for target in required do
    unless seen.contains target do throwError "Missing Release60 target: {target}"
  if count ≤ 8756 then throwError "New declarations were not included."
  logInfo m!"Release60 project audit passed: {count} declarations including private declarations; {required.size} required targets."
  logInfo "Allowed axioms only: propext, Classical.choice, Quot.sound."
  logInfo "Both final manuscript theorems use ordinary normal/Picard hypotheses and intrinsic formal triviality. All quantitative models are internal constructions; arbitrary-extension and choice-free versions are checked. All background inputs remain explicit; no new background."

#print axioms Ueda.Manuscript.theorem_1_1
#print axioms Ueda.Manuscript.theorem_1_2
#print axioms Ueda.Manuscript.theorem_1_1_intrinsic
#print axioms Ueda.Manuscript.theorem_1_2_intrinsic
#print axioms Ueda.Manuscript.constructed_extension_germ_comparison

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets := #[`Ueda.Manuscript.theorem_1_1, `Ueda.Manuscript.theorem_1_2_reference_arbitrary,
    `Ueda.Manuscript.theorem_1_1_intrinsic, `Ueda.Manuscript.theorem_1_2_reference]
  let forbidden := #[`Ueda.Main.PreparedCover, `Ueda.Main.SmallDivisorControl,
    `Ueda.Conormal.Frame, `Ueda.Conormal.CenterFlatFraming,
    `Ueda.Conormal.UnitarySheafPresentation, `Ueda.Geometry.NormalizedEstimateData,
    `Ueda.Flat.EuclideanClassMetric, `Ueda.Background.CompactUnitaryCochainContinuity, `Ueda.Background.SmoothUniformUeda]
  for target in targets do
    let some info := env.find? target | throwError "Missing final theorem: {target}"
    let mut ty := info.type
    let mut count : Nat := 0
    let mut running := true
    while running do
      match ty with
      | .forallE name dom body _ =>
        for bad in forbidden do
          if (dom.find? (fun e => e.isConstOf bad)).isSome then
            throwError "Non-manuscript input: {target}, binder {name}, type {bad}"
        if target == `Ueda.Manuscript.theorem_1_1_intrinsic || target == `Ueda.Manuscript.theorem_1_2_reference then
          if (dom.find? (fun e => e.isConstOf `Ueda.Ordinary.ExtensionOf)).isSome then
            throwError "Choice-free theorem still requests an extension: {target}"
        count := count + 1
        ty := body
      | .letE _ _ _ body _ => ty := body
      | _ => running := false
    for bad in forbidden do
      if (ty.find? (fun e => e.isConstOf bad)).isSome then
        throwError "Internal model remains in final conclusion: {target}, {bad}"
    if (ty.find? (fun e => e.isConstOf `Ueda.Manuscript.InfiniteType ||
        e.isConstOf `Ueda.Manuscript.InfiniteTypeOfNormal)).isNone then
      throwError "Missing intrinsic formal condition: {target}"
    logInfo m!"Final statement audit passed: {target}; {count} input binders; no constructed model or BG-019; intrinsic conclusion."

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let bgProof := `Ueda.compactUnitaryCochainContinuity
  let some info := env.find? bgProof | throwError "BG-019 proof missing"
  -- `import all` makes the kernel-checked proof body available for this
  -- additional kind check; ordinary module exports erase theorem bodies.
  let .thmInfo _ := info | throwError "BG-019 was not supplied by a theorem"
  let mut ty := info.type
  while let .forallE name dom body _ := ty do
    if (dom.find? (fun e => match e with
      | .const n _ => (`Ueda.Background).isPrefixOf n || (`Ueda.Literature).isPrefixOf n
      | _ => false)).isSome then
      throwError "BG-019 proof still has an external premise: {name}"
    ty := body
  for target in #[`Ueda.Ordinary.extension_germ_independent_proved,
      `Ueda.Manuscript.constructed_extension_germ_comparison_proved] do
    let some info := env.find? target | throwError "Missing comparison: {target}"
    if (info.type.find? (fun e => e.isConstOf
        `Ueda.Background.CompactUnitaryCochainContinuity)).isSome then
      throwError "BG-019 remains in a release comparison signature: {target}"
  logInfo "BG-019 discharge audit passed: theorem proof without external background input; both germ comparisons omit BG-019."

#print axioms Ueda.compactUnitaryCochainContinuity
#print axioms Ueda.Literature.smoothUniformUeda_of_reference
#print axioms Ueda.Manuscript.theorem_1_2_reference
#print axioms Ueda.Manuscript.theorem_1_2_reference_arbitrary
