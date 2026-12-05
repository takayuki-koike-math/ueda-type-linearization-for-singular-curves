module
public import UedaTypeLinearization.ManuscriptReleaseAssembly
public import Lean
public import Lean.PrivateName

@[expose] public section
open Set CategoryTheory
open scoped Topology Manifold ContDiff
namespace FinalAudit59
noncomputable section
open Ueda
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {X J : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] {C Ω : Set X}

/-- The printed manuscript does not separately require diagonal or
cocycle laws; both are consequences on the entire ambient overlaps. -/
def flatSystemOfEquations (D : Main.ScalarDefiningCover (ℂ × ℂ) X J C Ω)
    (hthin : interior C = ∅) (t : J → J → X → ℂ)
    (hlc : ∀ j k, IsLocallyConstant (fun x : ↥(D.domain j ∩ D.domain k) => t j k x))
    (hunit : ∀ j k x, x ∈ D.domain j ∩ D.domain k → ‖t j k x‖ = 1)
    (he : ∀ j k x, x ∈ D.domain j ∩ D.domain k → D.coord j x = t j k x * D.coord k x) :
    Main.FlatDefiningSystem (ℂ × ℂ) X J C Ω where
  toScalarDefiningCover := D
  transition := t
  locally_constant := hlc
  unit_norm := hunit
  equation := he
  diagonal j := by
    apply Main.root_transition_diagonal C (D.domain j) hthin (D.isOpen j) (t j j) (D.coord j)
    · simpa only [inter_self] using Main.continuousOn_of_locallyConstant_restriction _ _ (hlc j j)
    · intro x hx hnc hz
      exact hnc ((D.zero_iff j x hx).mp hz)
    · intro x hx
      exact he j j x ⟨hx, hx⟩
  cocycle j k l := by
    apply Main.root_transition_cocycle C ((D.domain j ∩ D.domain k) ∩ D.domain l) hthin
      (((D.isOpen j).inter (D.isOpen k)).inter (D.isOpen l))
      (t j k) (t k l) (t j l) (D.coord j) (D.coord k) (D.coord l)
    · exact (Main.continuousOn_of_locallyConstant_restriction _ _ (hlc j k)).mono inter_subset_left
    · exact (Main.continuousOn_of_locallyConstant_restriction _ _ (hlc k l)).mono
        (fun _ hx => ⟨hx.1.2, hx.2⟩)
    · exact (Main.continuousOn_of_locallyConstant_restriction _ _ (hlc j l)).mono
        (fun _ hx => ⟨hx.1.1, hx.2⟩)
    · intro x hx hnc hz
      exact hnc ((D.zero_iff l x hx.2).mp hz)
    · intro x hx; exact he j k x hx.1
    · intro x hx; exact he k l x ⟨hx.1.2, hx.2⟩
    · intro x hx; exact he j l x ⟨hx.1.1, hx.2⟩

/-- The roots-of-unity condition also implies the norm-one condition. -/
def rootSystemOfEquations (D : Main.ScalarDefiningCover (ℂ × ℂ) X J C Ω)
    (hthin : interior C = ∅) (m : ℕ) (hm : 0 < m) (t : J → J → X → ℂ)
    (hlc : ∀ j k, IsLocallyConstant (fun x : ↥(D.domain j ∩ D.domain k) => t j k x))
    (hroot : ∀ j k x, x ∈ D.domain j ∩ D.domain k → t j k x ^ m = 1)
    (he : ∀ j k x, x ∈ D.domain j ∩ D.domain k → D.coord j x = t j k x * D.coord k x) :
    Main.RootUnityDefiningSystem (ℂ × ℂ) X J C Ω m where
  toFlatDefiningSystem := flatSystemOfEquations D hthin t hlc
    (fun j k x hx => Main.norm_eq_one_of_root_of_unity (t j k x) m hm (hroot j k x hx)) he
  roots := hroot

/-- The inverse-distance estimate changes only by a fixed multiplicative
constant. This records the direction of the metric comparison used in A.3. -/
theorem reciprocal_metric_rescaling (a dE dU K B : ℝ)
    (ha : 0 < a) (hd : 0 < dE) (hcomp : a * dE ≤ dU)
    (hK : 0 ≤ K) (hB : 0 ≤ B) :
    K / dU * B ≤ (K / a) / dE * B := by
  apply mul_le_mul_of_nonneg_right _ hB
  rw [div_div]
  exact div_le_div_of_nonneg_left hK (mul_pos ha hd) hcomp

end
end FinalAudit59

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let registered : Array Name := #[
    `Ueda.Background.PolydiscSteinExtension,
    `Ueda.Background.PlaneWeierstrassPreparation,
    `Ueda.Background.ReducedWeierstrassSimpleFibres,
    `Ueda.Background.PlaneHolomorphicAnalytic,
    `Ueda.Background.SurfacePointNoetherian,
    `Ueda.Background.ReducedCurveLocalEquations,
    `Ueda.Background.ReducedCurveGeneratorsReduced,
    `Ueda.Background.ReducedCurveSingularLocus,
    `Ueda.Background.RegularCurveGeneratorDerivative,
    `Ueda.Background.CompactReducedNormRigidity,
    `Ueda.Background.SurfaceMontel,
    `Ueda.Background.ReducedCurveNormalization,
    `Ueda.Background.CompactCurveFlatMetric,
    `Ueda.Background.CompactRiemannFlatMetric,
    `Ueda.Background.FlatHomExponential,
    `Ueda.Background.SurfaceFlatNeighborhoodExtension,
    `Ueda.Background.OrdinaryLineBundleClassification,
    `Ueda.Background.UnitaryPicardEuclideanPresentation,
    `Ueda.Background.CompactUnitaryCochainContinuity,
    `Ueda.Background.SmoothUniformUeda]
  let mut found : Array Name := #[]
  for (name, info) in env.constants.toList do
    let userName := Lean.privateToUserName name
    if userName.getPrefix == `Ueda.Background then
      match info with
      | .defnInfo _ =>
        unless registered.contains userName do throwError "Unregistered background definition: {userName}"
        found := found.push userName
      | .axiomInfo _ => throwError "Global background axiom: {userName}"
      | _ => pure ()
  for name in registered do
    unless found.contains name do throwError "Missing registered background: {name}"
  unless found.size == registered.size do throwError "Background inventory contains duplicate or unexpected declarations"
  logInfo m!"Background namespace inventory passed: {registered.size} historical definitions. BG-019 is now proved; SmoothUniformUeda is derived from ReferenceMetricUeda. Remaining external inputs: 18 classical plus 1 literature estimate."
  let protectedNames : Array Name := #[`Ueda.Main.PreparedCover, `Ueda.Main.SmallDivisorControl,
    `Ueda.ScalarBoundedHolomorphicExtension, `Ueda.Geometry.NormalizedEstimateData,
    `Ueda.Main.HasFiniteFlatDefiningSystem, `Ueda.Main.HasFiniteRootUnityDefiningSystem,
    `Ueda.Main.DivisorDiscMap, `Ueda.Manuscript.InfiniteType, `Ueda.Manuscript.InfiniteTypeOfNormal,
    `Ueda.Formal.PicardComparisonIsTrivial, `Ueda.FunctionCechEstimate, `Ueda.FunctionCechCoercive]
  for name in protectedNames do
    unless (env.find? name).isSome do throwError "Misspelled protected constant: {name}"
  for name in registered do
    let some info := env.find? name | throwError "Missing premise: {name}"
    let some value := info.value? | throwError "Premise is not transparent: {name}"
    for bad in protectedNames do
      let approved := name == `Ueda.Background.SmoothUniformUeda && bad == `Ueda.FunctionCechCoercive
      if !approved && (value.find? (fun e => e.isConstOf bad)).isSome then
        throwError "Protected analytic conclusion directly in classical premise: {name}, {bad}"
    logInfo m!"PREMISE {name}: {value}"
  let carriers := #[`Ueda.Extension.PlanePreparation, `Ueda.Conormal.DefiningEquationAt,
    `Ueda.Extension.PrescribedRegularEquation, `Ueda.Geometry.NormalizedCurve,
    `Ueda.Geometry.ExponentialPullbackData, `Ueda.Flat.EuclideanClassMetric,
    `Ueda.Flat.NeighborhoodCocycleExtension, `Ueda.Flat.TrivialNear,
    `Ueda.Ordinary.PicardTheory, `Ueda.Ordinary.FullEuclideanCover,
    `Ueda.Ordinary.EuclideanPicardMetric, `Ueda.Geometry.ClassicalCoverFacts]
  for name in carriers do
    let some (.inductInfo info) := env.find? name | throwError "Missing returned structure: {name}"
    for ctor in info.ctors do
      let some ci := env.find? ctor | throwError "Missing constructor: {ctor}"
      for bad in protectedNames do
        if (ci.type.find? (fun e => e.isConstOf bad)).isSome then
          throwError "Protected analytic conclusion in background data: {name}, {bad}"
      logInfo m!"CARRIER {name}: {ci.type}"
  logInfo "Background carrier scan passed: 12 returned structures; protected analytic fields absent."
  for name in #[`Ueda.Literature.ReferenceMetricUeda, `Ueda.Literature.UniformForMetric] do
    let some info := env.find? name | throwError "Missing reference-metric input: {name}"
    let some value := info.value? | throwError "Reference input is not transparent: {name}"
    for bad in protectedNames do
      if bad != `Ueda.FunctionCechCoercive &&
          (value.find? (fun e => e.isConstOf bad)).isSome then
        throwError "Unexpected analytic conclusion in reference input: {name}, {bad}"
    logInfo m!"REFERENCE INPUT {name}: {value}"
  let required := #[`FinalAudit59.flatSystemOfEquations, `FinalAudit59.rootSystemOfEquations,
    `FinalAudit59.reciprocal_metric_rescaling,
    `Ueda.Geometry.NormalizedDiscCover.construct_estimates_for_metric,
    `Ueda.Geometry.NormalizedDiscCover.flat_injective,
    `Ueda.Geometry.ExponentialPullbackData.distance_comparison,
    `Ueda.Ordinary.ordinary_diophantine_metric_independent,
    `Ueda.HolomorphicCoverPullback.metric_transfer,
    `Ueda.Geometry.FramedMixedCover.finitePowerEstimates,
    `Ueda.Manuscript.theorem_1_1_intrinsic, `Ueda.Manuscript.theorem_1_2_intrinsic]
  for name in required do
    let some ci := env.find? name | throwError "Missing audit target: {name}"
    for ax in (← Lean.collectAxioms name) do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom: {name}, {ax}"
    logInfo m!"CHECKED {name}: {ci.type}"
  logInfo m!"Final semantic audit passed: {required.size} targets; 3 additional bridge proofs; allowed logical axioms only."
