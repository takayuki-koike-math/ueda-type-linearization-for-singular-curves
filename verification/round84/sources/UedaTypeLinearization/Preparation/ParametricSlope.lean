module
public import UedaTypeLinearization.Background.ParametricCauchyDivision
public import UedaTypeLinearization.Preparation.FixedPointDivision

/-! Division of a Taylor tail by the last coordinate preserves joint
analyticity. The apparent singularity at y=0 is removed using the already
proved parameter-dependent Cauchy quotient. -/
@[expose] public section
open Set Metric Filter Polynomial
open scoped Topology
namespace Ueda.Preparation
noncomputable section
open Extension
set_option backward.isDefEq.respectTransparency false

def ySlope (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  dslope (fun y => f (z.1, y)) 0 z.2

theorem y_mul_ySlope (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ) :
    z.2 * ySlope f z = f z - f (z.1, 0) := by
  simpa only [ySlope, sub_zero, smul_eq_mul] using
    sub_smul_dslope (fun y => f (z.1, y)) 0 z.2

theorem dslope_eq_of_division {f q : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (ball 0 r)) (hq : AnalyticOnNhd ℂ q (ball 0 r))
    (he : ∀ y ∈ ball (0 : ℂ) r, f y - f 0 = y * q y) :
    ∀ y ∈ ball (0 : ℂ) r, dslope f 0 y = q y := by
  have hn (y : ℂ) (hy : y ∈ ball 0 r) (hne : y ≠ 0) : dslope f 0 y = q y := by
    apply mul_left_cancel₀ hne
    simpa only [sub_zero, smul_eq_mul] using (sub_smul_dslope f 0 y).trans (he y hy)
  intro y hy
  by_cases hne : y = 0
  · subst y
    have heq : dslope f 0 =ᶠ[𝓝[≠] (0 : ℂ)] q := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hr)] with y hy hyb
      exact hn y hyb hy
    have hs := ((hf 0 (mem_ball_self hr)).dslope 0).continuousAt
    have hq0 := (hq 0 (mem_ball_self hr)).continuousAt
    exact tendsto_nhds_unique (hs.mono_left nhdsWithin_le_nhds)
      ((hq0.mono_left nhdsWithin_le_nhds).congr' heq.symm)
  · exact hn y hy hne

theorem analyticOnNhd_ySlope_inner (hA : Background.PlaneHolomorphicAnalytic)
    {U : Set ℂ} (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    (F : ℂ × ℂ → ℂ) (hF : AnalyticOnNhd ℂ F (U ×ˢ closedBall 0 r)) :
    AnalyticOnNhd ℂ (ySlope F) (U ×ˢ ball 0 r) := by
  let c : ℂ → ℕ → ℂ := fun _ n => if n = 1 then 1 else 0
  have hp (x y : ℂ) : (coefficientPolynomial c (1 + 1) x).eval y = y := by
    simp [coefficientPolynomial, c]
  have hc : ∀ i < 1 + 1, AnalyticOnNhd ℂ (fun x => c x i) U :=
    fun _ _ => analyticOnNhd_const
  have hn : ∀ x ∈ U, ∀ t ∈ sphere (0 : ℂ) r,
      (coefficientPolynomial c (1 + 1) x).eval t ≠ 0 := by
    intro x hx t ht
    rw [hp]
    intro he
    subst t
    have he : (0 : ℝ) = r := by simpa only [mem_sphere, dist_self] using ht
    linarith
  let Q : ℂ × ℂ → ℂ := fun z => coefficientCauchyQuotient c 1 z.1 r
    (fun t => F (z.1, t)) z.2
  have hQ : AnalyticOnNhd ℂ Q (U ×ˢ ball 0 r) :=
    analyticOnNhd_coefficientCauchyQuotient_joint hA hU c 1 hc r hr F
      (hF.mono (fun _ hz => ⟨hz.1, sphere_subset_closedBall hz.2⟩)) hn
  apply hQ.congr (hU.prod isOpen_ball)
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have hs : AnalyticOnNhd ℂ (fun t => F (x, t)) (closedBall 0 r) :=
    hF.comp (analyticOnNhd_const.prod analyticOnNhd_id) (fun t ht => ⟨hx, ht⟩)
  have hqs : AnalyticOnNhd ℂ (fun t => Q (x, t)) (ball 0 r) :=
    hQ.comp (analyticOnNhd_const.prod analyticOnNhd_id) (fun t ht => ⟨hx, ht⟩)
  have he : ∀ t ∈ ball (0 : ℂ) r, F (x, t) - F (x, 0) = t * Q (x, t) := by
    intro t ht
    have hd := coefficientContourPolynomial_cauchy_division c 1 x r hr
      (fun t => F (x, t)) hs (hn x hx) t ht
    have hz := coefficientContourPolynomial_eval_eq_of_root c 1 x r hr
      (fun t => F (x, t)) hs (hn x hx) 0 (mem_ball_self hr) (by rw [hp])
    have hconst : (coefficientContourPolynomial c 1 x r (fun t => F (x, t))).eval t =
        (coefficientContourPolynomial c 1 x r (fun t => F (x, t))).eval 0 := by
      simp [coefficientContourPolynomial, Polynomial.smul_eq_C_mul]
    rw [hconst, hz, hp] at hd
    exact hd
  exact (dslope_eq_of_division hr (hs.mono ball_subset_closedBall) hqs he y hy).symm

theorem analyticOnNhd_ySlope (hA : Background.PlaneHolomorphicAnalytic)
    {R r : ℝ} (hr : 0 < r) (F : ℂ × ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (planePolydisc R r)) :
    AnalyticOnNhd ℂ (ySlope F) (planePolydisc R r) := by
  have hinner : AnalyticOnNhd ℂ (ySlope F) (planePolydisc R (r / 2)) :=
    analyticOnNhd_ySlope_inner hA isOpen_ball (half_pos hr) F
      (hF.mono (fun z hz => ⟨hz.1, (closedBall_subset_ball (by linarith : r / 2 < r)) hz.2⟩))
  intro z hz
  by_cases hy : z.2 = 0
  · exact hinner z ⟨hz.1, by simpa [hy] using (mem_ball_self (x := (0 : ℂ)) (half_pos hr))⟩
  have hzero : AnalyticAt ℂ (fun w : ℂ × ℂ => F (w.1, 0)) z :=
    (hF (z.1, 0) ⟨hz.1, mem_ball_self hr⟩).comp_of_eq
      (show AnalyticAt ℂ (fun w : ℂ × ℂ => (w.1, (0 : ℂ))) z from
        analyticAt_fst.prod analyticAt_const) rfl
  have hd := ((hF z hz).sub hzero).div analyticAt_snd hy
  apply hd.congr
  filter_upwards [continuous_snd.continuousAt.eventually_ne hy] with w hw
  simp [ySlope, dslope_of_ne _ hw, slope_def_field]

end
end Ueda.Preparation
