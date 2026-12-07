module
public import UedaTypeLinearization.Normalization.GlobalCharts

/-! The normalization atlas is holomorphic. Its transition coordinate has
a holomorphic positive integral power and is continuous, so it is holomorphic
even at a branch center. The ambient map is holomorphic in these charts. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace Topology
open scoped Topology Manifold ContDiff
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]
namespace BranchSource
variable {C : Set X} (hC : Geometry.ReducedAnalyticCurve C)

theorem transition_analytic (a b : BranchSource C hC) :
    AnalyticOnNhd ℂ ((discChart hC a).symm.trans (discChart hC b))
      ((discChart hC a).symm.trans (discChart hC b)).source := by
  let e := (discChart hC a).symm.trans (discChart hC b)
  let A := curveModel C hC a.1
  let B := curveModel C hC b.1
  let n := (B.model.distinctBranch b.2).period
  have hn : 0 < n := (B.model.distinctBranch b.2).period_pos
  have hU : IsOpen e.source := e.open_source
  have hUa : e.source ⊆ ball 0 1 := by
    intro t ht
    exact discChart_target hC a ▸ ht.1
  have hmap (t : ℂ) (ht : t ∈ e.source) : A.branchDisc a.2 t ∈ B.chart.source := by
    have h := (ambientMap_source_mem hC b ((discChart hC a).symm t) ht.2).2.1
    rwa [ambientMap_discChart_symm hC a t (hUa ht)] at h
  have hchart : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ∞
      (fun t => B.chart (A.branchDisc a.2 t)) e.source :=
    B.chart_holomorphic.comp ((A.branchDisc_holomorphic a.2).mono hUa) hmap
  let F : ℂ → ℂ := fun t => (B.chart (A.branchDisc a.2 t)).1 / (B.model.radius : ℂ)
  have houter : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞
      (fun w : ℂ × ℂ => w.1 / (B.model.radius : ℂ)) :=
    (show ContDiff ℂ ∞ (fun w : ℂ × ℂ => w.1 / (B.model.radius : ℂ)) by fun_prop).contMDiff
  have hF : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ F e.source := houter.comp_contMDiffOn hchart
  have hFa : AnalyticOnNhd ℂ F e.source := fun t ht =>
    (hF.contDiffOn.differentiableOn (by simp)).analyticAt (hU.mem_nhds ht)
  have heq (t : ℂ) (ht : t ∈ e.source) : (e t)^n = F t := by
    have h := chart_projection hC b ((discChart hC a).symm t) ht.2
    rw [ambientMap_discChart_symm hC a t (hUa ht)] at h
    have ha : (B.model.radius : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt B.model.radius_pos
    apply (eq_div_iff ha).mpr
    calc
      (e t)^n * (B.model.radius : ℂ) = (B.model.radius : ℂ) * (e t)^n := mul_comm _ _
      _ = (B.chart (A.branchDisc a.2 t)).1 := h.symm
  apply analyticOnNhd_of_continuous_power e n hn e.source hU e.continuousOn
  intro t ht
  apply (hFa t ht).congr
  filter_upwards [hU.mem_nhds ht] with z hz
  exact (heq z hz).symm

instance : IsManifold 𝓘(ℂ) ∞ (BranchSource C hC) := by
  apply isManifold_of_contDiffOn 𝓘(ℂ) ∞ (BranchSource C hC)
  rintro e e' ⟨a,rfl⟩ ⟨b,rfl⟩
  simpa using (transition_analytic hC a b).contDiffOn_of_completeSpace

theorem ambientMap_holomorphic : ContMDiff 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ (ambientMap hC) := by
  intro a
  have h0 : (0 : ℂ) ∈ ball 0 (1 : ℝ) := mem_ball_self (by norm_num)
  have hD := ((curveModel C hC a.1).branchDisc_holomorphic a.2).contMDiffAt
    (isOpen_ball.mem_nhds h0)
  have he : (ambientMap hC ∘ (discChart hC a).symm) =ᶠ[𝓝 (0 : ℂ)]
      (curveModel C hC a.1).branchDisc a.2 := by
    filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    exact ambientMap_discChart_symm hC a t ht
  have hcomp : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ∞
      (ambientMap hC ∘ (discChart hC a).symm) 0 := hD.congr_of_eventuallyEq he
  rw [contMDiffAt_iff_source]
  change ContMDiffWithinAt 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ∞
    (ambientMap hC ∘ (discChart hC a).symm) (Set.range (id : ℂ → ℂ)) (discChart hC a a)
  rw [Set.range_id,contMDiffWithinAt_univ,discChart_center]
  exact hcomp

end BranchSource
end
end Ueda.Normalization
