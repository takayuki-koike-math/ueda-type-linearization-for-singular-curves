module
public import UedaTypeLinearization.CoverConstruction.NormalizationGeometry
public import UedaTypeLinearization.UedaEstimate.LocalOscillation

@[expose] public section
open Set Filter Metric
open scoped Topology Manifold ContDiff
namespace Ueda.UedaEstimate
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ∞ Y]
open Geometry

def quarter (D : HolomorphicDisc Y) : HolomorphicDisc Y where
  chart := D.chart
  center := D.center
  radius := D.radius / 4
  radius_pos := by have := D.radius_pos; positivity
  ball_target := (ball_subset_ball (by have := D.radius_pos; linarith)).trans D.ball_target
  forward := D.forward
  inverse := D.inverse

theorem quarter_subset (D : HolomorphicDisc Y) : (quarter D).domain ⊆ D.domain := by
  intro y hy
  exact ⟨hy.1, (ball_subset_ball (by change D.radius / 4 ≤ D.radius; have := D.radius_pos; linarith)) hy.2⟩

theorem disc_nonempty (D : HolomorphicDisc Y) : D.domain.Nonempty := by
  have ht := D.ball_target (mem_ball_self D.radius_pos)
  exact ⟨D.chart.symm D.center, D.chart.map_target ht,
    by change D.chart (D.chart.symm D.center) ∈ ball _ _; rw [D.chart.right_inv ht]; exact mem_ball_self D.radius_pos⟩

theorem exists_quarter_subordinate (y : Y) (U : Set Y) (hU : IsOpen U) (hy : y ∈ U) :
    ∃ D : HolomorphicDisc Y, y ∈ (quarter D).domain ∧ D.domain ⊆ U := by
  let e := chartAt ℂ y
  have hsrc : y ∈ e.source := mem_chart_source ℂ y
  have htarget : e y ∈ e.target := e.map_source hsrc
  have hpre : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e y) :=
    (e.symm.isOpen_inter_preimage hU).mem_nhds
      ⟨htarget, by change e.symm (e y) ∈ U; rwa [e.left_inv hsrc]⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hpre
  let D : HolomorphicDisc Y := {
    chart := e, center := e y, radius := r, radius_pos := hr
    ball_target := hball.trans inter_subset_left
    forward := contMDiffOn_chart, inverse := contMDiffOn_chart_symm }
  refine ⟨D, ⟨hsrc, mem_ball_self (by dsimp [quarter, D]; positivity)⟩, ?_⟩
  intro z hz
  have hh := (hball hz.2).2
  change e.symm (e z) ∈ U at hh
  rwa [e.left_inv hz.1] at hh

structure QuarterDiscCover {J : Type} (V : J → Set Y) where
  Index : Type
  [finite : Fintype Index]
  disc : Index → HolomorphicDisc Y
  index : Index → J
  subordinate : ∀ i, (disc i).domain ⊆ V (index i)
  covers : ∀ y, ∃ i, y ∈ (quarter (disc i)).domain

attribute [instance] QuarterDiscCover.finite

theorem exists_quarterDiscCover [CompactSpace Y] {J : Type} (V : J → Set Y)
    (hV : ∀ j, IsOpen (V j)) (hcover : ∀ y, ∃ j, y ∈ V j) :
    Nonempty (QuarterDiscCover V) := by
  classical
  choose j hj using hcover
  choose D hD hsub using fun y => exists_quarter_subordinate y (V (j y)) (hV _) (hj y)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun y => (quarter (D y)).domain) (fun y => (quarter (D y)).isOpen)
    (by intro y _; exact mem_iUnion.mpr ⟨y, hD y⟩)
  refine ⟨{ Index := ↥t, disc := fun i => D i.val, index := fun i => j i.val
            subordinate := fun i => hsub i.val, covers := ?_ }⟩
  intro y
  obtain ⟨i, hi, hy⟩ := mem_iUnion₂.mp (ht (mem_univ y))
  exact ⟨⟨i, hi⟩, hy⟩

theorem locallyHolomorphic_contMDiffOn {U : Set Y} (hU : IsOpen U) {f : Y → ℂ}
    (hf : LocallyHolomorphicOnSubset 𝓘(ℂ) U f) : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ f U := by
  intro y hy
  obtain ⟨W, hW, hyW, g, hg, he⟩ := hf y hy
  apply ((hg.contMDiffAt (hW.mem_nhds hyW)).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hU.mem_nhds hy, hW.mem_nhds hyW] with z hz hzW
  exact (he ⟨hz, hzW⟩).symm

theorem disc_coordinate_differentiable (D : HolomorphicDisc Y) {f : Y → ℂ}
    (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ f D.domain) :
    DifferentiableOn ℂ (fun z => f (D.chart.symm z)) (ball D.center D.radius) := by
  have hc : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ (fun z => f (D.chart.symm z))
      (ball D.center D.radius) := by
    apply hf.comp (D.inverse.mono D.ball_target)
    intro z hz
    exact ⟨D.chart.map_target (D.ball_target hz),
      by change D.chart (D.chart.symm z) ∈ ball _ _; rwa [D.chart.right_inv (D.ball_target hz)]⟩
  exact hc.contDiffOn.differentiableOn (by simp)

theorem disc_oscillation (D : HolomorphicDisc Y) {f : Y → ℂ}
    (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ f D.domain)
    (hbound : ∀ y ∈ D.domain, ‖f y‖ ≤ 1) {y z : Y}
    (hy : y ∈ (quarter D).domain) (hz : z ∈ (quarter D).domain) :
    ‖f y - f z‖ ≤ 4 * (1 - ‖f z‖) := by
  have hb : ∀ w ∈ ball D.center D.radius, ‖f (D.chart.symm w)‖ ≤ 1 := by
    intro w hw
    exact hbound _ ⟨D.chart.map_target (D.ball_target hw),
      by change D.chart (D.chart.symm w) ∈ ball _ _; rwa [D.chart.right_inv (D.ball_target hw)]⟩
  have hh := UedaNext.disc_oscillation_quarter D.radius_pos
    (disc_coordinate_differentiable D hf) hb hy.2 hz.2
  change ‖f (D.chart.symm (D.chart y)) - f (D.chart.symm (D.chart z))‖ ≤
    4 * (1 - ‖f (D.chart.symm (D.chart z))‖) at hh
  simpa only [D.chart.left_inv hy.1, D.chart.left_inv hz.1] using hh

theorem disc_deficit (D : HolomorphicDisc Y) {f : Y → ℂ}
    (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ f D.domain)
    (hbound : ∀ y ∈ D.domain, ‖f y‖ ≤ 1) {y z : Y}
    (hy : y ∈ (quarter D).domain) (hz : z ∈ (quarter D).domain) :
    1 - ‖f y‖ ≤ 5 * (1 - ‖f z‖) := by
  have hh := disc_oscillation D hf hbound hy hz
  have hn := norm_sub_norm_le (f z) (f y)
  rw [norm_sub_rev] at hn
  linarith

end
end Ueda.UedaEstimate
