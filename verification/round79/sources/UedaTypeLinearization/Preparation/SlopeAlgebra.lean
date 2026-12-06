module
public import UedaTypeLinearization.Preparation.ParametricSlope

/-! Algebra and finite Taylor identities for the actual regularized difference
quotient, including its value at the origin. -/
@[expose] public section
open Set Filter Metric
open scoped Topology BigOperators
namespace Ueda.Preparation
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem dslope_congr_at_zero {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g)
    {y : ℂ} (hy : f y = g y) : dslope f 0 y = dslope g 0 y := by
  by_cases hz : y = 0
  · subst y
    simpa only [dslope_same] using h.deriv_eq
  · simp only [dslope_of_ne _ hz, slope_def_field, hy, h.self_of_nhds]

theorem dslope_add (f g : ℂ → ℂ) (hf : DifferentiableAt ℂ f 0)
    (hg : DifferentiableAt ℂ g 0) (y : ℂ) :
    dslope (f + g) 0 y = dslope f 0 y + dslope g 0 y := by
  by_cases hz : y = 0
  · subst y
    simpa only [dslope_same] using (hf.hasDerivAt.add hg.hasDerivAt).deriv
  · simp only [dslope_of_ne _ hz, slope_def_field, Pi.add_apply]
    ring

theorem dslope_smul (c : ℂ) (f : ℂ → ℂ) (hf : DifferentiableAt ℂ f 0) (y : ℂ) :
    dslope (c • f) 0 y = c • dslope f 0 y := by
  by_cases hz : y = 0
  · subst y
    simpa only [dslope_same] using (hf.hasDerivAt.const_smul c).deriv
  · simp only [dslope_of_ne _ hz, slope_def_field, Pi.smul_apply, smul_eq_mul]
    ring

theorem dslope_mul_coordinate (f : ℂ → ℂ) (hf : DifferentiableAt ℂ f 0) (y : ℂ) :
    dslope (fun t => t * f t) 0 y = f y := by
  by_cases hz : y = 0
  · subst y
    simpa only [dslope_same, Pi.mul_def, id_eq, one_mul, zero_mul, add_zero] using
      ((hasDerivAt_id (0 : ℂ)).mul hf.hasDerivAt).deriv
  · simp [dslope_of_ne _ hz, slope_def_field, hz]

theorem ySlope_congr {R r : ℝ} (hr : 0 < r) {f g : ℂ × ℂ → ℂ}
    (he : EqOn f g (Extension.planePolydisc R r)) :
    EqOn (ySlope f) (ySlope g) (Extension.planePolydisc R r) := by
  intro z hz
  apply dslope_congr_at_zero ?_ (he hz)
  filter_upwards [ball_mem_nhds (0 : ℂ) hr] with y hy
  exact he ⟨hz.1, hy⟩

theorem iterate_ySlope_congr {R r : ℝ} (hr : 0 < r) {f g : ℂ × ℂ → ℂ}
    (he : EqOn f g (Extension.planePolydisc R r)) (n : ℕ) :
    EqOn (ySlope^[n] f) (ySlope^[n] g) (Extension.planePolydisc R r) := by
  induction n with
  | zero => exact he
  | succ n ih => simpa only [Function.iterate_succ_apply'] using ySlope_congr hr ih

theorem iterate_ySlope_slice (n : ℕ) (f : ℂ × ℂ → ℂ) (x : ℂ) :
    (fun y => (ySlope^[n] f) (x, y)) = (Function.swap dslope (0 : ℂ))^[n] (fun y => f (x, y)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext y
    simp only [Function.iterate_succ_apply', ySlope, Function.swap]
    rw [ih]

theorem finite_taylor_identity (f : ℂ × ℂ → ℂ) (n : ℕ) (z : ℂ × ℂ) :
    f z = (∑ i ∈ Finset.range n, (ySlope^[i] f) (z.1, 0) * z.2 ^ i) +
      z.2 ^ n * (ySlope^[n] f) z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := y_mul_ySlope (ySlope^[n] f) z
    rw [← Function.iterate_succ_apply' ySlope n f] at he
    rw [Finset.sum_range_succ, ih]
    rw [pow_succ]
    linear_combination -z.2 ^ n * he

theorem analyticOnNhd_iterate_ySlope (hA : Background.PlaneHolomorphicAnalytic)
    {R r : ℝ} (hr : 0 < r) {f : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Extension.planePolydisc R r)) (n : ℕ) :
    AnalyticOnNhd ℂ (ySlope^[n] f) (Extension.planePolydisc R r) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    simpa only [Function.iterate_succ_apply'] using analyticOnNhd_ySlope hA hr _ ih

end
end Ueda.Preparation
