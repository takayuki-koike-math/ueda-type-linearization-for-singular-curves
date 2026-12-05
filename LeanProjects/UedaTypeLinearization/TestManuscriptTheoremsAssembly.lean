module
public import UedaTypeLinearization.ManuscriptTheoremsAssembly
public import Lean
public import Lean.PrivateName
@[expose] public section
open Ueda Set CategoryTheory
open scoped Topology Manifold ContDiff
namespace Round58Regression
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {X J : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] {C Ω : Set X}

theorem intrinsic_iff_every_extension
    (hC : Geometry.ReducedAnalyticCurve C) (hc : IsCompact C)
    (hCartier : Background.ReducedCurveLocalEquations X)
    (hReduced : Background.ReducedCurveGeneratorsReduced X)
    (hExt : Background.SurfaceFlatNeighborhoodExtension X)
    (hmax : Background.CompactReducedNormRigidity X) (Pic : Ordinary.PicardTheory C)
    {N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C)}
    (A : Geometry.ManuscriptNormalPresentation C hC hCartier hReduced N)
    (hf : Ordinary.manuscriptNormalClass A ∈ Pic.unitary) :
    Manuscript.InfiniteTypeOfNormal C hC hCartier hReduced Pic A ↔
      ∀ L : Ordinary.ExtensionOf Pic (Ordinary.manuscriptNormalClass A),
        Manuscript.InfiniteType C hC hCartier hReduced L.val := by
  obtain ⟨L⟩ := Manuscript.exists_normal_extension C hC hc hExt hCartier hReduced Pic A hf
  constructor
  · intro h M
    exact (Manuscript.infiniteTypeOfNormal_iff_arbitrary C hC hCartier hReduced Pic A hmax hc M).mp h
  · intro h
    exact (Manuscript.infiniteTypeOfNormal_iff_arbitrary C hC hCartier hReduced Pic A hmax hc L).mpr (h L)

theorem arbitrary_extension_comparison_is_nearby
    (Pic : Ordinary.PicardTheory C) (N : Ordinary.PicardClass C)
    (hcontinuity : Background.CompactUnitaryCochainContinuity X)
    (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve C) (hc : IsCompact C)
    (L M : Ordinary.ExtensionOf Pic N) :
    ∃ G : Flat.GermIso L.val M.val, IsOpen G.neighborhood ∧ C ⊆ G.neighborhood ∧
      G.neighborhood ⊆ (⋃ j, L.val.domain j) ∩ (⋃ k, M.val.domain k) := by
  obtain ⟨G⟩ := Ordinary.extension_germ_independent Pic N hcontinuity hmax hC hc L M
  exact ⟨G, G.neighborhood_open, G.contains_center, G.in_both_neighborhoods⟩

theorem root_endpoint_uses_full_ambient_lc (m : ℕ)
    (F : Main.RootUnityDefiningSystem (ℂ × ℂ) X J C Ω m) (j k : J) :
    IsLocallyConstant (fun x : ↥(F.domain j ∩ F.domain k) => F.transition j k x) ∧
      (∀ x ∈ F.domain j ∩ F.domain k, ‖F.transition j k x‖ = 1) ∧
      (∀ x ∈ F.domain j ∩ F.domain k, F.transition j k x ^ m = 1) :=
  ⟨F.locally_constant j k, F.unit_norm j k, F.roots j k⟩

theorem disc_endpoint_retains_multiplicity (m : ℕ) (F : Main.DivisorDiscMap (ℂ × ℂ) X C m) :
    IsProperMap F.toMap ∧ Function.Surjective F.toMap ∧
      ∀ p (hp : p ∈ C),
        Ideal.span {Main.scalarPointGerm F.domain F.isOpen F.toFun F.holomorphic p (F.contains hp)} =
          centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p ^ m :=
  ⟨F.proper, F.surjective, F.multiplicity⟩

theorem normal_class_is_actual_dual_conormal
    (hC : Geometry.ReducedAnalyticCurve C)
    (hCartier : Background.ReducedCurveLocalEquations X)
    (hReduced : Background.ReducedCurveGeneratorsReduced X)
    {N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C)}
    (A : Geometry.ManuscriptNormalPresentation C hC hCartier hReduced N) :
    Ordinary.manuscriptNormalClass A = Ordinary.classOf C (Ordinary.normalLine C hC hCartier hReduced) :=
  Ordinary.manuscriptNormalClass_eq A

theorem order_in_P_is_order_in_Pic (Pic : Ordinary.PicardTheory C) (L : Pic.UnitaryClass)
    (hf : letI := Pic.group; IsOfFinOrder L.val) :
    letI := Pic.group; orderOf L = orderOf L.val ∧ 0 < orderOf L.val := by
  letI := Pic.group
  exact ⟨Ordinary.unitary_order_eq_picard Pic L, orderOf_pos_iff.mpr hf⟩
end
end Round58Regression

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let required : Array Name := #[
    `Round58Regression.intrinsic_iff_every_extension,
    `Round58Regression.arbitrary_extension_comparison_is_nearby,
    `Round58Regression.root_endpoint_uses_full_ambient_lc,
    `Round58Regression.disc_endpoint_retains_multiplicity,
    `Round58Regression.normal_class_is_actual_dual_conormal,
    `Round58Regression.order_in_P_is_order_in_Pic]
  let mut count : Nat := 0
  let mut seen : Array Name := #[]
  for (name, _) in env.constants.toList do
    let userName := Lean.privateToUserName name
    if (`Round58Regression).isPrefixOf userName then
      count := count + 1
      seen := seen.push userName
      for ax in (← Lean.collectAxioms name) do
        unless allowed.contains ax do throwError "Unexpected axiom dependency: {name} uses {ax}"
  for target in required do
    unless seen.contains target do throwError "Missing Round58 regression: {target}"
  logInfo m!"Round58 regression audit passed: {count} declarations; {required.size} required targets."
  logInfo "Allowed axioms only: propext, Classical.choice, Quot.sound."
