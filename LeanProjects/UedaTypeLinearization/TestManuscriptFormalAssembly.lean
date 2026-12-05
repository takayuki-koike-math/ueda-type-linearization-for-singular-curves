module
public import UedaTypeLinearization.ManuscriptFormalAssembly
public import Lean
public import Lean.PrivateName
@[expose] public section
open Ueda Set TopologicalSpace CategoryTheory
open scoped Topology Manifold ContDiff
namespace Round57Regression
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] {C Ω Ψ : Set X}

theorem divisor_atlas_independent (D : Main.ScalarDefiningCover (ℂ × ℂ) X J C Ω)
    (F : Main.ScalarDefiningCover (ℂ × ℂ) X K C Ψ) (hp : interior C = ∅) :
    D.cartierClass hp = F.cartierClass hp := D.cartierClass_independent F hp

theorem prepared_divisor_is_ordinary [Fintype J] (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1))
    (hp : interior P.Z = ∅) : P.scalarDefiningCover.cartierClass hp = Formal.cartierLineClass P hp :=
  Formal.ordinary_cartierClass_prepared P hp

theorem flat_ambient_germ_is_constant (U : Set X) (hU : IsOpen U) (f : X → ℂ)
    (hlc : IsLocallyConstant (fun p : U => f p)) (p : X) (hp : p ∈ U) :
    Main.scalarPointGerm U hU f (Formal.ambient_lc_holomorphic hU f hlc) p hp =
      holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({p} : Set X) (f p) :=
  Formal.ambient_lc_germ hU f hlc _ p hp

theorem arbitrary_extension_independent (P : Ordinary.PicardTheory C)
    (hmax : Background.CompactReducedNormRigidity X) (hC : Geometry.ReducedAnalyticCurve C)
    (hc : IsCompact C) (hCartier : Background.ReducedCurveLocalEquations X)
    (hReduced : Background.ReducedCurveGeneratorsReduced X)
    (L M : Flat.NeighborhoodPresentation C) (he : L.centerClass P = M.centerClass P) :
    Manuscript.InfiniteType C hC hCartier hReduced L ↔ Manuscript.InfiniteType C hC hCartier hReduced M :=
  Manuscript.infiniteType_extension_independent C hC hCartier hReduced P hmax hc L M he

theorem inverse_normal_convention {V : J → Set X}
    {t : Flat.Cocycle (fun j => (Subtype.val : C → X) ⁻¹' V j)}
    (H : Flat.NeighborhoodCocycleExtension C V t K) :
    H.normalModel.transition = H.transition⁻¹ := rfl

theorem comparison_has_actual_tensor_meaning (hC : Geometry.ReducedAnalyticCurve C)
    (hCartier : Background.ReducedCurveLocalEquations X)
    (hReduced : Background.ReducedCurveGeneratorsReduced X) (L : Flat.NeighborhoodPresentation C) :
    Formal.TensorRepresents C (Manuscript.divisorClass C hC hCartier hReduced) L.formalClass⁻¹
      (Manuscript.comparisonClass C hC hCartier hReduced L) :=
  Manuscript.comparison_is_tensor C hC hCartier hReduced L
end
end Round57Regression

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let required : Array Name := #[
    `Round57Regression.divisor_atlas_independent,
    `Round57Regression.prepared_divisor_is_ordinary,
    `Round57Regression.flat_ambient_germ_is_constant,
    `Round57Regression.arbitrary_extension_independent,
    `Round57Regression.inverse_normal_convention,
    `Round57Regression.comparison_has_actual_tensor_meaning]
  let mut count : Nat := 0
  let mut seen : Array Name := #[]
  for (name, _) in env.constants.toList do
    let userName := Lean.privateToUserName name
    if (`Round57Regression).isPrefixOf userName then
      count := count + 1
      seen := seen.push userName
      for ax in (← Lean.collectAxioms name) do
        unless allowed.contains ax do throwError "Unexpected axiom dependency: {name} uses {ax}"
  for target in required do
    unless seen.contains target do throwError "Missing Round57 regression: {target}"
  logInfo m!"Round57 regression audit passed: {count} declarations; {required.size} required targets."
  logInfo "Allowed axioms only: propext, Classical.choice, Quot.sound."
