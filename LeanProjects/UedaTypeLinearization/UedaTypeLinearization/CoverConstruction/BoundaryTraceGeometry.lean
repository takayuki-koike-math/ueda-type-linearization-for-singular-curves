module

public import UedaTypeLinearization.LocalExtension.TransverseLocalInverse
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Compactness.Compact

/-!
# Boundary points of a zero set, approached through the same local branch

Round14: new proof scripts, UNCOMPILED in the delivery environment.
No new background proposition is introduced. A boundary trace is not a
property of arbitrary open sets. We prove it from vertical regularity and
strict avoidance of the fibre boundary, then transport it along a map on a
compact closed box. No global numbering of roots is used.
-/

@[expose] public section
open Set Metric Filter
open scoped Topology ContDiff
namespace Ueda.Extension
noncomputable section

/-- The closed box is used as a compact container, not assumed equal to an
arbitrary domain's closure. -/
def closedPlanePolydisc (a b : ℝ) : Set (ℂ × ℂ) :=
  closedBall (0 : ℂ) a ×ˢ closedBall (0 : ℂ) b

theorem isCompact_closedPlanePolydisc (a b : ℝ) :
    IsCompact (closedPlanePolydisc a b) :=
  (isCompact_closedBall (0 : ℂ) a).prod (isCompact_closedBall (0 : ℂ) b)

theorem planePolydisc_subset_closed (a b : ℝ) :
    planePolydisc a b ⊆ closedPlanePolydisc a b :=
  fun _ hz => ⟨ball_subset_closedBall hz.1, ball_subset_closedBall hz.2⟩

theorem closure_planePolydisc_subset_closed (a b : ℝ) :
    closure (planePolydisc a b) ⊆ closedPlanePolydisc a b :=
  closure_minimal (planePolydisc_subset_closed a b)
    (isClosed_closedBall.prod isClosed_closedBall)

/-- Keeping an open neighborhood does not destroy approach to a closure point. -/
theorem mem_closure_inter_open_at {Y : Type*} [TopologicalSpace Y]
    {A W : Set Y} {x : Y} (hx : x ∈ closure A) (hW : IsOpen W) (hxW : x ∈ W) :
    x ∈ closure (A ∩ W) := by
  apply _root_.mem_closure_iff.mpr
  intro U hU hxU
  obtain ⟨y, hyUW, hyA⟩ := _root_.mem_closure_iff.mp hx (U ∩ W)
    (hU.inter hW) ⟨hxU, hxW⟩
  exact ⟨y, hyUW.1, hyA, hyUW.2⟩

/-- Move the base coordinate inside the horizontal disc while staying on ONE
local zero branch. In particular the center may be on the base boundary.
The branch is already constructed by the verified inverse-function proof. -/
theorem TransverseInverseBranch.mem_closure_zero_polydisc
    {s : ℂ × ℂ → ℂ} {R a b : ℝ} {p : ℂ × ℂ}
    (B : TransverseInverseBranch s (planePolydisc R b) p)
    (ha : 0 < a) (hpa : p.1 ∈ closedBall (0 : ℂ) a) :
    p ∈ closure {z | z ∈ planePolydisc a b ∧ s z = 0} := by
  let A : Set ℂ := ball (0 : ℂ) a ∩ ball p.1 B.horizontalRadius
  let g : ℂ → ℂ × ℂ := fun t => B.chart.symm (t, 0)
  have hzero : (p.1, (0 : ℂ)) ∈ B.targetBox :=
    ⟨mem_ball_self B.horizontal_pos, mem_ball_self B.transverse_pos⟩
  have hg : ContinuousAt g p.1 := by
    change ContinuousAt (fun t : ℂ => B.chart.symm (t, (0 : ℂ))) p.1
    exact ContinuousAt.comp₂ (B.inverse_analytic _ hzero).continuousAt
      (continuousAt_id : ContinuousAt (fun t : ℂ => t) p.1) continuousAt_const
  have hcenter : g p.1 = p := by
    have h := B.chart.left_inv B.center_source
    rw [B.chart_eq] at h
    change B.chart.symm (p.1, s p) = p at h
    simpa only [B.center_zero] using h
  have hpcl : p.1 ∈ closure (ball (0 : ℂ) a) := by
    rw [closure_ball (0 : ℂ) (ne_of_gt ha)]
    exact hpa
  have hpA : p.1 ∈ closure A :=
    mem_closure_inter_open_at hpcl isOpen_ball (mem_ball_self B.horizontal_pos)
  have hmap : MapsTo g A {z | z ∈ planePolydisc a b ∧ s z = 0} := by
    intro t ht
    have htbox : (t, (0 : ℂ)) ∈ B.targetBox :=
      ⟨ht.2, mem_ball_self B.transverse_pos⟩
    have hpoint : g t = (t, B.Y (t, 0)) := by
      apply Prod.ext
      · exact B.inverse_first_coordinate htbox
      · rfl
    rw [hpoint]
    exact ⟨⟨ht.1, (B.graph_mem_original_domain htbox).2⟩,
      B.inverse_equation htbox⟩
  have h := hg.continuousWithinAt.mem_closure hpA hmap
  rwa [hcenter] at h

/-- All zeroes in the closed box are limits of zeroes in its open box.
Only nonzero base coordinates need the inverse theorem. At the singular
central fibre, strict root containment already gives an interior point. -/
theorem zero_mem_closure_planePolydisc_of_vertical
    (s : ℂ × ℂ → ℂ) (R a b : ℝ) (ha : 0 < a) (haR : a < R)
    (hs : AnalyticOnNhd ℂ s (planePolydisc R b))
    (hside : ∀ z ∈ closedPlanePolydisc a b, s z = 0 → ‖z.2‖ < b)
    (hvertical : ∀ z ∈ closedPlanePolydisc a b, z.1 ≠ 0 → s z = 0 →
      deriv (fun t => s (z.1, t)) z.2 ≠ 0) :
    ∀ z ∈ closedPlanePolydisc a b, s z = 0 →
      z ∈ closure {w | w ∈ planePolydisc a b ∧ s w = 0} := by
  intro z hz hz0
  have hzb : z.2 ∈ ball (0 : ℂ) b := mem_ball_zero_iff.mpr (hside z hz hz0)
  by_cases hza : z.1 ∈ ball (0 : ℂ) a
  · exact subset_closure ⟨⟨hza, hzb⟩, hz0⟩
  · have hx0 : z.1 ≠ 0 := by
      intro heq
      exact hza (by simpa only [heq] using (mem_ball_self ha : (0 : ℂ) ∈ ball 0 a))
    have hzV : z ∈ planePolydisc R b := ⟨closedBall_subset_ball haR hz.1, hzb⟩
    obtain ⟨B⟩ := exists_transverseInverseBranch s (planePolydisc R b)
      (isOpen_ball.prod isOpen_ball) z hzV (hs z hzV) hz0 (hvertical z hz hx0 hz0)
    exact B.mem_closure_zero_polydisc ha hz.1

/-- The boundary-trace form used later in the manuscript. -/
theorem boundary_trace_planePolydisc_of_vertical
    (s : ℂ × ℂ → ℂ) (R a b : ℝ) (ha : 0 < a) (haR : a < R)
    (hs : AnalyticOnNhd ℂ s (planePolydisc R b))
    (hside : ∀ z ∈ closedPlanePolydisc a b, s z = 0 → ‖z.2‖ < b)
    (hvertical : ∀ z ∈ closedPlanePolydisc a b, z.1 ≠ 0 → s z = 0 →
      deriv (fun t => s (z.1, t)) z.2 ≠ 0) :
    {z | s z = 0} ∩ closure (planePolydisc a b) ⊆
      closure {z | z ∈ planePolydisc a b ∧ s z = 0} := by
  intro z hz
  exact zero_mem_closure_planePolydisc_of_vertical s R a b ha haR hs hside hvertical
    z (closure_planePolydisc_subset_closed a b hz.2) hz.1

/-- A continuous image of a compact container contains the closure of the
image of every subset. This handles actual charts without global continuity. -/
theorem closure_image_subset_compact_container
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]
    (f : Y → Z) {A K : Set Y} (hAK : A ⊆ K) (hK : IsCompact K)
    (hf : ContinuousOn f K) : closure (f '' A) ⊆ f '' K :=
  closure_minimal (image_mono hAK) (hK.image_of_continuousOn hf).isClosed

/-- Transport zero-set approximation through the actual coordinate map.
The approximation statement is proved from branches above, not asserted as
an abstract property of arbitrary open sets. -/
theorem boundary_trace_image_of_compact_container
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]
    (f : Y → Z) (s : Z → ℂ) {A K : Set Y}
    (hAK : A ⊆ K) (hK : IsCompact K) (hf : ContinuousOn f K)
    (htrace : ∀ z ∈ K, s (f z) = 0 →
      z ∈ closure {w | w ∈ A ∧ s (f w) = 0}) :
    {x | s x = 0} ∩ closure (f '' A) ⊆
      closure {x | x ∈ f '' A ∧ s x = 0} := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := closure_image_subset_compact_container f hAK hK hf hx.2
  have hcont : ContinuousWithinAt f {w | w ∈ A ∧ s (f w) = 0} z :=
    (hf z hz).mono (fun w hw => hAK hw.1)
  exact hcont.mem_closure (htrace z hz hx.1)
    (fun w hw => ⟨mem_image_of_mem f hw.1, hw.2⟩)

end
end Ueda.Extension
