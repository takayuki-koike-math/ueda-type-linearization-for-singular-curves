module
public import UedaTypeLinearization.Normalization.CurvePathTopology
public import UedaTypeLinearization.Normalization.LocalMaximum

/-! Maximum modulus at an actual singular curve point, using the constructed
finite parametrizations. No global normalization theorem is used. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace Topology
open scoped Topology Manifold ContDiff
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Extension
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

theorem SurfaceModel.eq_of_norm_maximum {C : Set X} {p : X} (S : SurfaceModel C p)
    (f : X → ℂ) (hf : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f S.ambient)
    (hmax : ∀ q ∈ C ∩ S.ambient, ‖f q‖ ≤ ‖f p‖) (q : ↥(C ∩ S.domain)) : f q.val = f p := by
  have hfa := Geometry.analytic_surfaceEquation Background.planeHolomorphicAnalytic_proved
    p S.ambient S.isOpen f hf
  have hm : ∀ z ∈ surfaceChartDomain p S.ambient, surfaceEquationInChart p S.equation z = 0 →
      ‖surfaceEquationInChart p f z‖ ≤ ‖surfaceEquationInChart p f 0‖ := by
    intro z hz hzero
    change ‖f ((centeredSurfaceChart p).symm z)‖ ≤ ‖f ((centeredSurfaceChart p).symm 0)‖
    rw [centeredSurfaceChart_inverse_zero]
    exact hmax _ ⟨(S.zero_iff _ hz.2).mp hzero, hz.2⟩
  have h := S.model.eq_of_norm_maximum (surfaceEquationInChart p f) hfa hm (S.toRoot q)
  change f (S.fromRoot (S.toRoot q)).val = f ((centeredSurfaceChart p).symm 0) at h
  rwa [S.fromRoot_toRoot, centeredSurfaceChart_inverse_zero] at h

theorem ambient_local_maximum (C : Set X) (hC : Geometry.ReducedAnalyticCurve C)
    (p : C) (W : Set X) (hW : IsOpen W) (hpW : p.val ∈ W)
    (f : X → ℂ) (hf : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f W)
    (hm : IsLocalMax (fun q : C => ‖f q.val‖) p) :
    ∀ᶠ q : C in 𝓝 p, f q.val = f p.val := by
  obtain ⟨A, hAsub, hA, hpA⟩ := mem_nhds_iff.mp hm
  obtain ⟨V, hV, he⟩ := isOpen_induced_iff.mp hA
  have hpV : p.val ∈ V := show p ∈ Subtype.val ⁻¹' V from he.symm ▸ hpA
  obtain ⟨S, hS⟩ := exists_surfaceModel_within C hC p.val p.property
    (W ∩ V) (hW.inter hV) ⟨hpW, hpV⟩
  have hmax : ∀ q ∈ C ∩ S.ambient, ‖f q‖ ≤ ‖f p.val‖ := by
    intro q hq
    exact hAsub (show (⟨q, hq.1⟩ : C) ∈ A from he ▸ (hS hq.2).2)
  have hhol := hf.mono (fun q hq => (hS hq).1)
  filter_upwards [(S.domain_open.preimage continuous_subtypeVal).mem_nhds S.center_mem_domain] with q hq
  exact S.eq_of_norm_maximum f hhol hmax ⟨q.val, q.property, hq⟩

def CurveHolomorphicAt (C : Set X) (f : C → ℂ) (p : C) : Prop :=
  ∃ (W : Set X), IsOpen W ∧ p.val ∈ W ∧ ∃ a : X → ℂ,
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ a W ∧ ∀ q : C, q.val ∈ W → f q = a q.val

theorem CurveHolomorphicAt.continuousAt {C : Set X} {f : C → ℂ} {p : C}
    (hf : CurveHolomorphicAt C f p) : ContinuousAt f p := by
  obtain ⟨W, hW, hpW, a, ha, he⟩ := hf
  have hagree : f =ᶠ[𝓝 p] (fun q : C => a q.val) := by
    filter_upwards [(hW.preimage continuous_subtypeVal).mem_nhds hpW] with q hq
    exact he q hq
  exact ((ha.continuousOn.continuousAt (hW.mem_nhds hpW)).comp
    continuous_subtypeVal.continuousAt).congr_of_eventuallyEq hagree

theorem CurveHolomorphicAt.local_maximum {C : Set X} (hC : Geometry.ReducedAnalyticCurve C)
    {f : C → ℂ} {p : C} (hf : CurveHolomorphicAt C f p)
    (hm : IsLocalMax (norm ∘ f) p) : ∀ᶠ q in 𝓝 p, f q = f p := by
  obtain ⟨W, hW, hpW, a, ha, he⟩ := hf
  have hagree : f =ᶠ[𝓝 p] (fun q : C => a q.val) := by
    filter_upwards [(hW.preimage continuous_subtypeVal).mem_nhds hpW] with q hq
    exact he q hq
  have hma : IsLocalMax (fun q : C => ‖a q.val‖) p := by
    filter_upwards [hm, hagree] with q hq hqe
    change ‖a q.val‖ ≤ ‖a p.val‖
    rw [← hqe, ← he p hpW]
    exact hq
  have hconst := ambient_local_maximum C hC p W hW hpW a ha hma
  filter_upwards [hagree, hconst] with q hqe hqc
  exact hqe.trans (hqc.trans hagree.self_of_nhds.symm)

end
end Ueda.Normalization
