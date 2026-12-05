module
public import UedaTypeLinearization.UedaEstimate.NormalizedCochainEstimate
public import UedaTypeLinearization.UedaEstimate.CompactCochainNorm

/-! Ueda's uniform Cech estimate, proved from local complex analysis,
finite open covers, and the already registered qualitative flat Lie geometry.
No Ueda estimate or general-manifold L2 estimate is an input. -/

@[expose] public section
open Set Metric
open scoped Manifold ContDiff
namespace Ueda.UedaEstimate
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
open Geometry Flat Literature

theorem normalized_distance_estimate
    (hMetric : Background.CompactRiemannFlatMetric Y)
    (hLie : Background.FlatHomExponential)
    {J : Type} (V : J → Set Y) (hV : ∀ j, IsOpen (V j))
    (hcover : ∀ y, ∃ j, y ∈ V j) (Q : EuclideanClassMetric V) :
    ∃ L : ℝ, 0 < L ∧ ∀ (t : Cocycle V) (a : J → Y → ℂ),
      (∀ j, ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ (a j) (V j)) →
      (∀ j x, x ∈ V j → ‖a j x‖ ≤ 1) →
      (∀ e : ℝ, 0 < e → ∃ j x, x ∈ V j ∧ 1 - e < ‖a j x‖) →
      ∀ B : ℝ, 0 ≤ B →
      (∀ j k x, x ∈ V j → x ∈ V k → ‖t.toComplex V j k x * a k x - a j x‖ ≤ B) →
      metricDistance Q (classOf V t) ≤ L * B := by
  obtain ⟨D⟩ := exists_quarterDiscCover V hV hcover
  obtain ⟨R⟩ := hMetric inferInstance D.Index (fun i => quarter (D.disc i)) D.covers
  obtain ⟨c, hc, hcomp⟩ := refinement_distance_lower V hLie D.inner D.refinement
    (fun _ => rfl) (fun i => (quarter (D.disc i)).isOpen) D.covers Q R
  obtain ⟨G, hG, hgauge⟩ := gauge_transition_distance_bound D.inner R
  obtain ⟨K, hK, htrans⟩ := finite_cover_deficit_constant D.inner
    (fun i => (quarter (D.disc i)).isOpen) (fun i => disc_nonempty (quarter (D.disc i))) D.covers
  have hKpos : 0 < K := lt_of_lt_of_le (by norm_num) hK
  have hdiam : ∃ T : ℝ, 0 < T ∧ ∀ x, metricDistance Q x ≤ T := by
    letI := Q.metric
    letI := Q.compact
    exact compact_distance_bound (H := Class V)
  obtain ⟨T, hT, hdiam⟩ := hdiam
  let L := G * (1 + 20 * K) / c + 2 * K * T + 1
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L, hL, ?_⟩
  intro t a ha hab hmax B hB hδ
  by_cases hsmall : 2 * K * B < 1
  · have hnorm (j k : J) (x : Y) (hj : x ∈ V j) (hk : x ∈ V k) :
        ‖a j x‖ ≤ ‖a k x‖ + B :=
      unitary_norm_comparison (t.toComplex_unit V j k x) (hδ j k x hj hk)
    have hdef := D.normalized_deficit hK htrans a ha hab hmax B hB hnorm
    obtain ⟨u, hu⟩ := D.normalized_phase_gauge hK a ha hab t B hB hsmall hdef hδ
    have hg := hgauge (D.refinement.pull V D.inner t) u ((1 + 20 * K) * B)
      (by positivity) hu
    have hlower := hcomp (classOf V t)
    rw [Refinement.pullClass_mk] at hlower
    have hlocal : metricDistance Q (classOf V t) ≤ G * (1 + 20 * K) / c * B := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hc).mpr
      nlinarith
    apply hlocal.trans
    apply mul_le_mul_of_nonneg_right _ hB
    dsimp [L]
    have hh : 0 ≤ 2 * K * T := by positivity
    linarith
  · have hlarge : 1 ≤ 2 * K * B := le_of_not_gt hsmall
    have hmul := mul_le_mul_of_nonneg_right hlarge hT.le
    have hnonneg : 0 ≤ (G * (1 + 20 * K) / c) * B := by positivity
    have hd := hdiam (classOf V t)
    dsimp [L]
    nlinarith

/-- All continuous locally holomorphic cochains are covered, not merely
cochains for which a finite supremum was supplied as a premise. -/
theorem uniform_for_metric
    (hMetric : Background.CompactRiemannFlatMetric Y)
    (hLie : Background.FlatHomExponential)
    {J : Type} (V : J → Set Y) (hV : ∀ j, IsOpen (V j))
    (hcover : ∀ y, ∃ j, y ∈ V j) (Q : EuclideanClassMetric V) :
    UniformForMetric V Q := by
  obtain ⟨L, hL, hnormest⟩ := normalized_distance_estimate hMetric hLie V hV hcover Q
  refine ⟨L, hL, ?_⟩
  intro t ht a ha B hB hδ
  have hdpos : 0 < metricDistance Q (classOf V t) := by
    letI := Q.metric
    exact dist_pos.mpr ht.symm
  have hahol (j : J) : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ (a j) (V j) :=
    locallyHolomorphic_contMDiffOn (hV j) (by simpa only [univ_inter] using ha j)
  have hdel (j k : J) (x : Y) (hj : x ∈ V j) (hk : x ∈ V k) :
      ‖t.toComplex V j k x * a k x - a j x‖ ≤ B :=
    hδ j k x ⟨mem_univ _, hj⟩ ⟨mem_univ _, hk⟩
  have hncomp (j k : J) (x : Y) (hj : x ∈ V j) (hk : x ∈ V k) :
      ‖a j x‖ ≤ ‖a k x‖ + B :=
    unitary_norm_comparison (t.toComplex_unit V j k x) (hdel j k x hj hk)
  obtain ⟨M, hM, hupper, happrox⟩ := cochain_sup V hV hcover a
    (fun j => (hahol j).continuousOn) B hB hncomp
  by_cases hM0 : M = 0
  · intro j x hx
    exact (hupper j x hx.2).trans (by rw [hM0]; positivity)
  have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
  let f (j : J) (x : Y) : ℂ := a j x / (M : ℂ)
  have hnorm (j : J) (x : Y) : ‖f j x‖ = ‖a j x‖ / M := by
    simp only [f, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
  have hf (j : J) : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ (f j) (V j) := by
    have hh := (hahol j).mul (contMDiffOn_const (c := (M : ℂ)⁻¹))
    convert hh using 1
    funext x
    simp only [f, div_eq_mul_inv, Pi.mul_apply]
  have hfb (j : J) (x : Y) (hx : x ∈ V j) : ‖f j x‖ ≤ 1 := by
    rw [hnorm, div_le_one hMpos]
    exact hupper j x hx
  have hfapprox (e : ℝ) (he : 0 < e) : ∃ j x, x ∈ V j ∧ 1 - e < ‖f j x‖ := by
    obtain ⟨j, x, hx, hh⟩ := happrox (e * M) (mul_pos he hMpos)
    refine ⟨j, x, hx, ?_⟩
    rw [hnorm, lt_div_iff₀ hMpos]
    nlinarith
  have hfdel (j k : J) (x : Y) (hj : x ∈ V j) (hk : x ∈ V k) :
      ‖t.toComplex V j k x * f k x - f j x‖ ≤ B / M := by
    have he : t.toComplex V j k x * f k x - f j x =
        (t.toComplex V j k x * a k x - a j x) / (M : ℂ) := by dsimp [f]; ring
    rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
    exact div_le_div_of_nonneg_right (hdel j k x hj hk) hM
  have hdist := hnormest t f hf hfb hfapprox (B / M) (div_nonneg hB hM) hfdel
  have hmul : M * metricDistance Q (classOf V t) ≤ L * B := by
    rw [← mul_div_assoc] at hdist
    have hh := (le_div_iff₀ hMpos).mp hdist
    nlinarith
  intro j x hx
  have hj := mul_le_mul_of_nonneg_right (hupper j x hx.2) hdpos.le
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hdpos).mpr
  exact hj.trans hmul

end
end Ueda.UedaEstimate

namespace Ueda
open scoped Manifold ContDiff

/-- The former literature input is now a theorem under the same previously
listed qualitative metric and Lie premises. -/
theorem referenceMetricUeda_proved {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ∞ Y] [T2Space Y]
    (hMetric : Background.CompactRiemannFlatMetric Y)
    (hLie : Background.FlatHomExponential) : Literature.ReferenceMetricUeda Y := by
  intro hm ht hc hn J hJ D hcover
  letI := hm
  letI := ht
  letI := hc
  letI := hn
  letI := hJ
  obtain ⟨Q⟩ := hMetric hc J D hcover
  exact ⟨Q, UedaEstimate.uniform_for_metric hMetric hLie (fun j => (D j).domain)
    (fun j => (D j).isOpen) hcover Q⟩

theorem smoothUniformUeda_proved {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ∞ Y] [T2Space Y]
    (hMetric : Background.CompactRiemannFlatMetric Y)
    (hLie : Background.FlatHomExponential) : Background.SmoothUniformUeda Y :=
  Literature.smoothUniformUeda_of_reference hLie (referenceMetricUeda_proved hMetric hLie)

end Ueda
