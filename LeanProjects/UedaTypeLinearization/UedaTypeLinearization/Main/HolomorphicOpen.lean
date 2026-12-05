module

public import UedaTypeLinearization.MinimalStrategyCore
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic

/-!
# A local image-neighbourhood lemma for holomorphic manifold functions

Source status: NOT COMPILED. Written against the pinned mathlib source.

`ContDiff` of order infinity is not silently identified with order omega.
Instead, a complex line through the base point reduces the assertion to
one complex variable; there the Cauchy theorem supplies analyticity and
the existing open-mapping theorem applies. The inherited actual manifold
charts, rather than a global Euclidean-space assumption, are used.
-/

open scoped Topology Manifold ContDiff
open Set Filter Metric

namespace Ueda.Main

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A complex-smooth function that is not locally constant at a point
maps its open domain to a neighbourhood of the value at that point. -/
public theorem contDiffOn_image_mem_nhds_of_not_locally_constant
    (f : E → ℂ) (Ω : Set E) (hΩ : IsOpen Ω) (p : E) (hp : p ∈ Ω)
    (hf : ContDiffOn ℂ ∞ f Ω)
    (hnc : ¬ ∀ᶠ x in 𝓝 p, f x = f p) :
    f '' Ω ∈ 𝓝 (f p) := by
  classical
  obtain ⟨r, hr, hrΩ⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hp)
  obtain ⟨q, hq, hneq⟩ :
      ∃ q ∈ ball p (r / 2), f q ≠ f p := by
    by_contra! h
    apply hnc
    filter_upwards [ball_mem_nhds p (half_pos hr)] with q hq
    exact h q hq
  let ray : ℂ → E := fun z => p + z • (q - p)
  let g : ℂ → ℂ := f ∘ ray
  have hqnorm : ‖q - p‖ < r / 2 := by
    simpa only [mem_ball, dist_eq_norm] using hq
  have hmap : MapsTo ray (ball (0 : ℂ) 2) Ω := by
    intro z hz
    apply hrΩ
    have hz' : ‖z‖ < 2 := by simpa only [mem_ball, dist_zero_right] using hz
    change dist (ray z) p < r
    calc
      dist (ray z) p = ‖z‖ * ‖q - p‖ := by
        simp [ray, dist_eq_norm, norm_smul]
      _ ≤ 2 * ‖q - p‖ := mul_le_mul_of_nonneg_right hz'.le (norm_nonneg _)
      _ < r := by linarith
  have hray : ContDiff ℂ ∞ ray :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hg : ContDiffOn ℂ ∞ g (ball (0 : ℂ) 2) :=
    hf.comp hray.contDiffOn hmap
  have hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 2) :=
    (hg.differentiableOn (by simp)).analyticOnNhd isOpen_ball
  have hzero : (0 : ℂ) ∈ ball (0 : ℂ) 2 := mem_ball_self (by norm_num)
  have hone : (1 : ℂ) ∈ ball (0 : ℂ) 2 := by norm_num
  have hgnc : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), g z = g 0 := by
    intro hc
    have heq : EqOn g (fun _ => g 0) (ball (0 : ℂ) 2) :=
      hga.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball (0 : ℂ) 2).isPreconnected hzero hc
    apply hneq
    simpa [g, ray] using heq hone
  have hopen : 𝓝 (g 0) ≤ Filter.map g (𝓝 (0 : ℂ)) :=
    (hga 0 hzero).eventually_constant_or_nhds_le_map_nhds.resolve_left hgnc
  have himage : g '' ball (0 : ℂ) 2 ∈ 𝓝 (g 0) :=
    hopen (image_mem_map (ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 2)))
  have hsub : g '' ball (0 : ℂ) 2 ⊆ f '' Ω := by
    rintro z ⟨w, hw, rfl⟩
    exact ⟨ray w, hmap hw, rfl⟩
  have hlarge : f '' Ω ∈ 𝓝 (g 0) := mem_of_superset himage hsub
  simpa [g, ray] using hlarge

end NormedSpace

section Manifold

variable {E X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

/-- The local image statement transported through an actual manifold
chart. No global chart or global nonconstancy assumption is used. -/
public theorem contMDiffOn_image_mem_nhds_of_not_locally_constant
    (f : X → ℂ) (Ω : Set X) (hΩ : IsOpen Ω) (p : X) (hp : p ∈ Ω)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f Ω)
    (hnc : ¬ ∀ᶠ x in 𝓝 p, f x = f p) :
    f '' Ω ∈ 𝓝 (f p) := by
  let e := chartAt E p
  let g : E → ℂ := f ∘ e.symm
  let W := complexChartDomain (E := E) p Ω
  have hW : IsOpen W := complexChartDomain_isOpen p Ω hΩ
  have hpW : e p ∈ W := complexChartDomain_mem p Ω hp
  have hg : ContDiffOn ℂ ∞ g W := contDiffOn_complexChart_pullback f p Ω hf
  have hgnc : ¬ ∀ᶠ y in 𝓝 (e p), g y = g (e p) := by
    intro hconst
    apply hnc
    have hcont : Tendsto e (𝓝 p) (𝓝 (e p)) :=
      (e.continuousAt (mem_chart_source E p)).tendsto
    have hsource : ∀ᶠ x in 𝓝 p, x ∈ e.source :=
      e.open_source.mem_nhds (mem_chart_source E p)
    filter_upwards [hcont.eventually hconst, hsource] with x hx hs
    simpa only [g, Function.comp_apply, e.left_inv hs,
      e.left_inv (mem_chart_source E p)] using hx
  have himage := contDiffOn_image_mem_nhds_of_not_locally_constant g W hW (e p) hpW hg hgnc
  have hsub : g '' W ⊆ f '' Ω := by
    rintro z ⟨y, hy, rfl⟩
    exact ⟨e.symm y, complexChartDomain_inverse_mem p Ω hy, rfl⟩
  have hlarge : f '' Ω ∈ 𝓝 (g (e p)) := mem_of_superset himage hsub
  simpa only [g, Function.comp_apply, e.left_inv (mem_chart_source E p)] using hlarge

/-- At a point of a zero set with empty interior, a function with exactly
that zero set on an open neighbourhood cannot be locally constant.
This is a topological observation, not an assumption of the open-mapping
conclusion. -/
public theorem not_locally_constant_of_thin_zero_set
    (f : X → ℂ) (Ω Z : Set X) (hΩ : IsOpen Ω)
    (hzero : ∀ x ∈ Ω, f x = 0 ↔ x ∈ Z)
    (hthin : interior Z = ∅) (p : X) (hpΩ : p ∈ Ω) (hpZ : p ∈ Z) :
    ¬ ∀ᶠ x in 𝓝 p, f x = f p := by
  intro hc
  have hfp : f p = 0 := (hzero p hpΩ).mpr hpZ
  have hZnhds : Z ∈ 𝓝 p := by
    filter_upwards [hc, hΩ.mem_nhds hpΩ] with x hx hxΩ
    exact (hzero x hxΩ).mp (hx.trans hfp)
  have hpint : p ∈ interior Z := mem_interior_iff_mem_nhds.mpr hZnhds
  rw [hthin] at hpint
  exact hpint

/-- A neighbourhood of a point in a thin zero fibre has an image containing
a neighbourhood of zero. This is the analytic input used to prove
surjectivity after the compact-boundary shrinking. -/
public theorem holomorphic_image_mem_nhds_zero
    (f : X → ℂ) (Ω Z : Set X) (hΩ : IsOpen Ω)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f Ω)
    (hzero : ∀ x ∈ Ω, f x = 0 ↔ x ∈ Z)
    (hthin : interior Z = ∅) (p : X) (hpΩ : p ∈ Ω) (hpZ : p ∈ Z)
    (W : Set X) (hW : IsOpen W) (hpW : p ∈ W) (hWΩ : W ⊆ Ω) :
    f '' W ∈ 𝓝 (0 : ℂ) := by
  have hnc := not_locally_constant_of_thin_zero_set f Ω Z hΩ hzero hthin p hpΩ hpZ
  have himage := contMDiffOn_image_mem_nhds_of_not_locally_constant
    f W hW p hpW (hf.mono hWΩ) hnc
  rwa [(hzero p hpΩ).mpr hpZ] at himage

end Manifold

end

end Ueda.Main
