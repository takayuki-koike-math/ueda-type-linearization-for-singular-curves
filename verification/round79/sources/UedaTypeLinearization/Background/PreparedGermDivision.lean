module
public import UedaTypeLinearization.Background.ParametricCauchyDivision
public import UedaTypeLinearization.LocalExtension.MonicRootLocalization

/-! Select the contour for every analytic dividend germ. The divisor is a
fixed prepared polynomial; the shrinking and boundary nonvanishing are
proved, not extra hypotheses on the dividend. -/
@[expose] public section
open Set Filter Metric Polynomial
open scoped Topology
namespace Ueda.Extension
noncomputable section

theorem prepared_polynomial_divides_every_germ
    (hAnalytic : Background.PlaneHolomorphicAnalytic)
    (c : ℂ → ℕ → ℂ) (k : ℕ) (R : ℝ) (hR : 0 < R)
    (hc : ∀ i < k + 1, AnalyticOnNhd ℂ (fun x => c x i) (ball 0 R))
    (htop : ∀ x ∈ ball (0 : ℂ) R, c x k = 1)
    (hlow : ∀ i < k, c 0 i = 0)
    (F : ℂ × ℂ → ℂ) (hF : AnalyticAt ℂ F 0) :
    ∃ r : AnalyticCoefficientGerm[X], r.degree < (k : WithBot ℕ) ∧
      ∃ q : ℂ × ℂ → ℂ, AnalyticAt ℂ q 0 ∧
      (F : Germ (𝓝 (0 : ℂ × ℂ)) ℂ) = AnalyticCoefficientGerm.planePolynomial r +
        ((fun z : ℂ × ℂ => (coefficientPolynomial c (k + 1) z.1).eval z.2) :
          Germ (𝓝 (0 : ℂ × ℂ)) ℂ) * (q : Germ (𝓝 (0 : ℂ × ℂ)) ℂ) := by
  obtain ⟨ε, hε, hεF⟩ := Metric.eventually_nhds_iff_ball.mp hF.eventually_analyticAt
  let ρ : ℝ := ε / 2
  have hρ : 0 < ρ := half_pos hε
  obtain ⟨b, hb, hroots⟩ := exists_root_containment_radius c k
    (fun i hi => (hc i (by omega) 0 (mem_ball_self hR)).continuousAt) hlow ρ hρ
  let a : ℝ := min R (min b ε) / 2
  have hmin : 0 < min R (min b ε) := lt_min hR (lt_min hb hε)
  have ha : 0 < a := half_pos hmin
  have has : a < min R (min b ε) := half_lt_self hmin
  have haR : a < R := has.trans_le (min_le_left _ _)
  have hab : a < b := has.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have haε : a < ε := has.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hFx : AnalyticOnNhd ℂ F (ball 0 a ×ˢ closedBall 0 ρ) := by
    intro z hz
    apply hεF z
    rw [mem_ball, dist_zero_right, Prod.norm_def]
    exact max_lt ((mem_ball_zero_iff.mp hz.1).trans haε)
      ((mem_closedBall_zero_iff.mp hz.2).trans_lt (half_lt_self hε))
  have hP : ∀ x ∈ ball (0 : ℂ) a, ∀ t ∈ sphere (0 : ℂ) ρ,
      (coefficientPolynomial c (k + 1) x).eval t ≠ 0 := by
    intro x hx t ht he
    have hlt := hroots x (ball_subset_ball hab.le hx)
      (htop x (ball_subset_ball haR.le hx)) t he
    have heq : ‖t‖ = ρ := by simpa only [mem_sphere, dist_zero_right] using ht
    exact (ne_of_lt hlt) heq
  exact analytic_parametric_division_germ hAnalytic isOpen_ball (mem_ball_self ha) c k
    (fun i hi => (hc i hi).mono (ball_subset_ball haR.le)) ρ hρ F hFx hP

end
end Ueda.Extension
