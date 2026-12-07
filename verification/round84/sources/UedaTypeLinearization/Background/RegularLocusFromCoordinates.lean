module
public import UedaTypeLinearization.Background.ReducedCurveGeometry
public import UedaTypeLinearization.LocalExtension.TransverseLocalInverse

/-! The regular locus is open by its actual chart definition. A nonzero
vertical derivative produces such a chart via the proved inverse theorem. -/
@[expose] public section
open Set Filter Metric
open scoped Topology Manifold ContDiff
namespace Ueda.Geometry
noncomputable section
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

theorem isOpen_regularLocus (C : Set X) : IsOpen {p | IsRegularAt C p} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨e, hp, he, hei, hz⟩ := hp
  filter_upwards [e.open_source.mem_nhds hp] with q hq
  exact ⟨e, hq, he, hei, hz⟩

theorem isClosed_singularSet (C : Set X) (hC : IsClosed C) : IsClosed (singularSet C) :=
  hC.inter (isOpen_regularLocus C).isClosed_compl

def transverseRegularChart {s : ℂ × ℂ → ℂ} {V : Set (ℂ × ℂ)} {p : ℂ × ℂ}
    (B : Extension.TransverseInverseBranch s V p) :
    OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) where
  toFun := B.chart
  invFun := B.chart.symm
  source := B.source
  target := B.targetBox
  map_source' := fun _ hx => hx.2
  map_target' := fun _ hx => B.inverse_mem_source hx
  left_inv' := fun _ hx => B.chart.left_inv hx.1
  right_inv' := fun _ hx => B.chart.right_inv (B.product_target hx)
  open_source := B.isOpen_source
  open_target := isOpen_ball.prod isOpen_ball
  continuousOn_toFun := B.chart.continuousOn.mono inter_subset_left
  continuousOn_invFun := B.chart.continuousOn_symm.mono B.product_target

theorem isRegularAt_of_vertical_deriv
    (C : Set X) (e : OpenPartialHomeomorph X (ℂ × ℂ))
    (he : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ e e.source)
    (hei : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ e.symm e.target)
    (V : Set (ℂ × ℂ)) (hV : IsOpen V) (s : ℂ × ℂ → ℂ)
    (hs : AnalyticOnNhd ℂ s V)
    (hzero : ∀ q ∈ e.source, e q ∈ V → (q ∈ C ↔ s (e q) = 0))
    (p : X) (hp : p ∈ e.source) (hpV : e p ∈ V) (hpC : p ∈ C)
    (hvertical : deriv (fun t => s ((e p).1, t)) (e p).2 ≠ 0) : IsRegularAt C p := by
  obtain ⟨B⟩ := Extension.exists_transverseInverseBranch s V hV (e p) hpV
    (hs _ hpV) ((hzero p hp hpV).mp hpC) hvertical
  let b := transverseRegularChart B
  have hb : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ b b.source := by
    change ContMDiffOn _ _ _ B.chart B.source
    rw [B.chart_eq]
    exact (B.analyticOnNhd_forward hs).contDiffOn_of_completeSpace.contMDiffOn
  have hbi : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ b.symm b.target :=
    B.inverse_analytic.contDiffOn_of_completeSpace.contMDiffOn
  refine ⟨e.trans b, ⟨hp, B.center_mem_source⟩, ?_, ?_, ?_⟩
  · exact hb.comp (he.mono inter_subset_left) (fun _ hz => hz.2)
  · exact hei.comp (hbi.mono inter_subset_left) (fun _ hz => hz.2)
  · intro q hq
    have hz := hzero q hq.1 (B.source_subset hq.2)
    change q ∈ C ↔ (B.chart (e q)).2 = 0
    rw [B.chart_eq]
    exact hz

end
end Ueda.Geometry
