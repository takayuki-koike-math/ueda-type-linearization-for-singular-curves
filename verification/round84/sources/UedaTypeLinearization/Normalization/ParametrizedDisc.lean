module
public import UedaTypeLinearization.Normalization.RamifiedRoot

/-! A genuine holomorphic disc in the original plane curve, including its
central point, constructed from Weierstrass preparation and finite monodromy. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace
open scoped Topology
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Extension
namespace PreparedModel.LogRoot
variable {s : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} {M : PreparedModel s Ω} (R : M.LogRoot)

theorem extension_zero : R.extension 0 = 0 := by
  let F : ℂ → ℂ := fun t =>
    (coefficientPolynomial M.preparation.coefficient (M.preparation.degree + 1)
      ((M.radius : ℂ) * t ^ R.period)).eval (R.extension t)
  have hzero : (0 : ℂ) ∈ ball 0 (1 : ℝ) := mem_ball_self (by norm_num)
  have hp : ContinuousAt F 0 := by
    have hpoly := analyticOnNhd_coefficientPolynomial_plane _ _ M.radius
      (‖R.extension 0‖ + 1) M.coefficient_analytic
      ((M.radius : ℂ) * (0 : ℂ) ^ R.period, R.extension 0)
      ⟨by simpa [zero_pow (ne_of_gt R.period_pos)] using
          (mem_ball_self M.radius_pos : (0 : ℂ) ∈ ball 0 M.radius),
        mem_ball_zero_iff.mpr (lt_add_one _)⟩
    exact (hpoly.comp (f := fun t : ℂ => ((M.radius : ℂ) * t ^ R.period, R.extension t))
      ((analyticAt_const.mul (analyticAt_id.pow R.period)).prod
        (R.extension_analytic 0 hzero))).continuousAt
  have he : F =ᶠ[𝓝[≠] (0 : ℂ)] (fun _ => 0) := by
    have hb : ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ ball 0 (1 : ℝ) := isOpen_ball.mem_nhds hzero
    filter_upwards [hb.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht ht0
    change F t = 0
    dsimp only [F]
    rw [R.extension_eq t ht0]
    exact R.ramifiedFunction_equation ⟨t, ⟨mem_ball_zero_iff.mp ht, ht0⟩⟩
  have hF0 : F 0 = 0 := tendsto_nhds_unique_of_eventuallyEq
    (hp.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds he
  dsimp only [F] at hF0
  rw [zero_pow (ne_of_gt R.period_pos), mul_zero,
    coefficientPolynomial_central_eval M.preparation.coefficient M.preparation.degree
      (M.preparation.leading_one 0 (mem_ball_self M.preparation.baseRadius_pos))
      M.preparation.lower_zero] at hF0
  exact eq_zero_of_pow_eq_zero hF0

theorem extension_equation (t : ℂ) (ht : t ∈ ball 0 1) :
    (coefficientPolynomial M.preparation.coefficient (M.preparation.degree + 1)
      ((M.radius : ℂ) * t ^ R.period)).eval (R.extension t) = 0 := by
  by_cases ht0 : t = 0
  · subst t
    rw [R.extension_zero, zero_pow (ne_of_gt R.period_pos), mul_zero,
      coefficientPolynomial_central_eval M.preparation.coefficient M.preparation.degree
        (M.preparation.leading_one 0 (mem_ball_self M.preparation.baseRadius_pos))
        M.preparation.lower_zero, zero_pow (ne_of_gt M.preparation.degree_pos)]
  · rw [R.extension_eq t ht0]
    exact R.ramifiedFunction_equation ⟨t, ⟨mem_ball_zero_iff.mp ht, ht0⟩⟩

theorem extension_bound (t : ℂ) (ht : t ∈ ball 0 1) :
    ‖R.extension t‖ < M.preparation.fiberRadius / 2 := by
  by_cases ht0 : t = 0
  · subst t
    rw [R.extension_zero, norm_zero]
    exact half_pos M.preparation.fiberRadius_pos
  · rw [R.extension_eq t ht0]
    exact R.ramifiedFunction_bound ⟨t, ⟨mem_ball_zero_iff.mp ht, ht0⟩⟩

def parametrization (t : ℂ) : ℂ × ℂ :=
  M.preparation.coordinateChange ((M.radius : ℂ) * t ^ R.period, R.extension t)

theorem parametrization_zero : R.parametrization 0 = 0 := by
  simp only [parametrization, R.extension_zero, zero_pow (ne_of_gt R.period_pos), mul_zero,
    Prod.mk_zero_zero, map_zero]

theorem parametrization_analytic : AnalyticOnNhd ℂ R.parametrization (ball 0 1) := by
  intro t ht
  exact (M.preparation.coordinateChange.analyticAt _).comp
    (f := fun u : ℂ => ((M.radius : ℂ) * u ^ R.period, R.extension u))
    ((analyticAt_const.mul (analyticAt_id.pow R.period)).prod (R.extension_analytic t ht))

theorem parametrization_in_curve (t : ℂ) (ht : t ∈ ball 0 1) :
    R.parametrization t ∈ Ω ∧ s (R.parametrization t) = 0 := by
  have hb : (M.radius : ℂ) * t ^ R.period ∈ ball 0 M.radius := by
    by_cases ht0 : t = 0
    · simp only [ht0, zero_pow (ne_of_gt R.period_pos), mul_zero]
      exact mem_ball_self M.radius_pos
    · exact (R.ramified_base ⟨t, ⟨mem_ball_zero_iff.mp ht, ht0⟩⟩).1
  let z : RootSpace M.family :=
    ⟨(⟨(M.radius : ℂ) * t ^ R.period, hb⟩, R.extension t), R.extension_equation t ht⟩
  exact M.ambient_point z

end PreparedModel.LogRoot
end
end Ueda.Normalization
