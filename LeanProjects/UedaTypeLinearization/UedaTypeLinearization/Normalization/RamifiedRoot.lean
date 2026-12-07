module
public import UedaTypeLinearization.Normalization.PuncturedDiscQuotient
public import Mathlib.Analysis.Complex.RemovableSingularity

/-! The periodic root descends to P(a t^n, h(t)) = 0. Boundedness
then removes the puncture, producing a convergent holomorphic parametrization. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace
open scoped Topology
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Extension
namespace PreparedModel.LogRoot
variable {s : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} {M : PreparedModel s Ω} (R : M.LogRoot)

theorem ramifiedFunction_equation (t : unitPuncture) :
    (coefficientPolynomial M.preparation.coefficient (M.preparation.degree + 1)
      ((M.radius : ℂ) * t.val ^ R.period)).eval (R.ramifiedFunction t.val) = 0 := by
  have h := R.equation ⟨R.period * Complex.log t.val, R.scaled_log_mem t⟩
  simpa only [Complex.exp_natCast_mul, Complex.exp_log t.property.2, ramifiedFunction] using h

theorem ramifiedFunction_bound (t : unitPuncture) :
    ‖R.ramifiedFunction t.val‖ < M.preparation.fiberRadius / 2 :=
  R.bound ⟨R.period * Complex.log t.val, R.scaled_log_mem t⟩

theorem ramified_base (t : unitPuncture) :
    (M.radius : ℂ) * t.val ^ R.period ∈ ball 0 M.radius ∧
      (M.radius : ℂ) * t.val ^ R.period ≠ 0 := by
  let z : logDomain := ⟨R.period * Complex.log t.val, R.scaled_log_mem t⟩
  have he : (logarithmicParameter M.radius M.radius_pos z).val =
      (M.radius : ℂ) * t.val ^ R.period := by
    change (M.radius : ℂ) * Complex.exp (R.period * Complex.log t.val) = _
    rw [Complex.exp_natCast_mul, Complex.exp_log t.property.2]
  exact ⟨he ▸ (logarithmicParameter M.radius M.radius_pos z).property,
    he ▸ logarithmicParameter_ne_zero M.radius M.radius_pos z⟩

theorem ramifiedFunction_analytic : AnalyticOnNhd ℂ R.ramifiedFunction unitPuncture := by
  apply M.analytic_root_lift _ unitPuncture.isOpen (fun t => (M.radius : ℂ) * t ^ R.period)
  · intro t _
    exact analyticAt_const.mul (analyticAt_id.pow R.period)
  · exact R.ramifiedFunction_continuousOn
  · intro t ht
    exact R.ramified_base ⟨t, ht⟩
  · intro t ht
    exact R.ramifiedFunction_equation ⟨t, ht⟩

def extension : ℂ → ℂ :=
  Function.update R.ramifiedFunction 0 (limUnder (𝓝[≠] (0 : ℂ)) R.ramifiedFunction)

theorem extension_eq (t : ℂ) (ht : t ≠ 0) : R.extension t = R.ramifiedFunction t :=
  Function.update_of_ne ht _ _

theorem extension_analytic : AnalyticOnNhd ℂ R.extension (ball 0 1) := by
  have hd : DifferentiableOn ℂ R.extension (ball 0 1) := by
    apply Complex.differentiableOn_update_limUnder_of_bddAbove
      (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1)))
    · intro t ht
      exact (R.ramifiedFunction_analytic t
        ⟨mem_ball_zero_iff.mp ht.1, ht.2⟩).differentiableAt.differentiableWithinAt
    · refine ⟨M.preparation.fiberRadius / 2, ?_⟩
      rintro y ⟨t, ht, rfl⟩
      exact (R.ramifiedFunction_bound ⟨t, ⟨mem_ball_zero_iff.mp ht.1, ht.2⟩⟩).le
  intro t ht
  exact hd.analyticAt (isOpen_ball.mem_nhds ht)

end PreparedModel.LogRoot
end
end Ueda.Normalization
