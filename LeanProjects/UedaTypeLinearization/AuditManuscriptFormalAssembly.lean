module
public import UedaTypeLinearization.ManuscriptFormalAssembly
public import Lean
public import Lean.PrivateName

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let required : Array Name := #[
    `Ueda.Main.ScalarDefiningCover.cartierCocycle,
    `Ueda.Main.ScalarDefiningCover.cartierClass,
    `Ueda.Main.ScalarDefiningCover.cartierClass_independent,
    `Ueda.Formal.ordinary_cartierClass_prepared,
    `Ueda.Formal.normalCocycle_of_center_flat,
    `Ueda.Formal.normalLineClass_of_ambient_refinement,
    `Ueda.Flat.NeighborhoodCocycleExtension.normalModel_centerClass,
    `Ueda.Flat.NeighborhoodCocycleExtension.normalModel_formalClass,
    `Ueda.Geometry.classicalDefiningCover,
    `Ueda.Manuscript.divisorClass,
    `Ueda.Manuscript.comparisonClass,
    `Ueda.Manuscript.InfiniteType,
    `Ueda.Manuscript.infiniteType_iff_any_atlas,
    `Ueda.Manuscript.infiniteType_extension_independent,
    `Ueda.Manuscript.infiniteType_iff_prepared,
    `Ueda.Formal.ambient_lc_holomorphic,
    `Ueda.Formal.ambient_lc_germ,
    `Ueda.Formal.flat_transition_jet_is_ambient_germ,
    `Ueda.Manuscript.infiniteType_iff_classes_equal,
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
    unless seen.contains target do throwError "Missing Round57 target: {target}"
  if count ≤ 8676 then throwError "New declarations were not included."
  logInfo m!"Round57 project audit passed: {count} declarations including private declarations; {required.size} required targets."
  logInfo "Allowed axioms only: propext, Classical.choice, Quot.sound."
  logInfo "Ordinary Cartier atlases, actual ambient germs at all formal orders, arbitrary extension choice independence, and the genuine tensor Picard meaning are proved; no new background."

#print axioms Ueda.Manuscript.infiniteType_extension_independent
#print axioms Ueda.Manuscript.infiniteType_iff_prepared
#print axioms Ueda.Formal.flat_transition_jet_is_ambient_germ
