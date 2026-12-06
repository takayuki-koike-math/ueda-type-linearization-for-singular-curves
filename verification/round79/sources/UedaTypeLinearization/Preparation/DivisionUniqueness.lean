module
public import UedaTypeLinearization.Preparation.ContractingDomain
public import UedaTypeLinearization.Preparation.PolynomialSlopes

/-! Uniqueness of analytic division, proved by the same Taylor-tail contraction
as preparation. No division-uniqueness premise is introduced. -/
@[expose] public section
open Set Filter Metric
open scoped Topology BigOperators
namespace Ueda.Preparation
noncomputable section
open Extension BoundedHolomorphic
set_option backward.isDefEq.respectTransparency false

theorem germ_division_unique (hA : Background.PlaneHolomorphicAnalytic)
    (P q : ℂ × ℂ → ℂ) (hP : AnalyticAt ℂ P 0) (hq : AnalyticAt ℂ q 0)
    (n : ℕ) (hc : ∀ᶠ y in 𝓝 (0 : ℂ), P (0, y) = y ^ n)
    (c : ℂ → ℕ → ℂ)
    (he : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ),
      P z * q z = ∑ i ∈ Finset.range n, c z.1 i * z.2 ^ i) :
    ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), q z = 0 := by
  have hb : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), ‖q z‖ < ‖q 0‖ + 1 :=
    hq.continuousAt.norm.eventually_lt_const (by linarith)
  obtain ⟨D, hD, hlocal⟩ := Metric.eventually_nhds_iff_ball.mp
    (hq.eventually_analyticAt.and (hb.and he))
  obtain ⟨R, hR, r, hr, p, hsub, hp, hs⟩ :=
    exists_contracting_polydisc P hP n hc D hD
  have hqa : AnalyticOnNhd ℂ q (planePolydisc R r) :=
    fun z hz => (hlocal z (hsub hz)).1
  have hqb : ∀ z ∈ planePolydisc R r, ‖q z‖ ≤ ‖q 0‖ + 1 :=
    fun z hz => (hlocal z (hsub hz)).2.1.le
  let a : Hol R r := ofFun q hqa (‖q 0‖ + 1) hqb
  have ha (z) (hz : z ∈ planePolydisc R r) : a.function z = q z :=
    ofFun_apply _ _ _ _ hz
  let Q := tailOperator hA (R := R) hr n
  let m : Hol R r := yCoordinate hr ^ n
  let e : Hol R r := m - p
  have hQ : Q (p * a) = 0 := by
    apply tailOperator_eq_zero_of_polynomial hA hr (p * a) n c
    intro z hz
    rw [function_mul (U := polydisc R r) _ _ hz, hp z hz, ha z hz]
    exact (hlocal z (hsub hz)).2.2
  have hm : Q (m * a) = a := tailOperator_mul_pow hA hr n a
  have hfix : a = Q (e * a) := by
    change a = Q ((m - p) * a)
    rw [sub_mul, map_sub, hm, hQ, sub_zero]
  have hsmall : ‖Q‖ * ‖e‖ < 1 :=
    (mul_le_mul_of_nonneg_right (norm_tailOperator_le hA hr n) (norm_nonneg _)).trans_lt hs
  have hbound : ‖a‖ ≤ (‖Q‖ * ‖e‖) * ‖a‖ := calc
    ‖a‖ = ‖Q (e * a)‖ := congrArg norm hfix
    _ ≤ ‖Q‖ * ‖e * a‖ := Q.le_opNorm _
    _ ≤ ‖Q‖ * (‖e‖ * ‖a‖) := mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
    _ = (‖Q‖ * ‖e‖) * ‖a‖ := (mul_assoc _ _ _).symm
  have haz : a = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg a])
  have hnhds : planePolydisc R r ∈ 𝓝 (0 : ℂ × ℂ) :=
    (isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hR, mem_ball_self hr⟩
  filter_upwards [hnhds] with z hz
  rw [← ha z hz, haz, function_zero (U := polydisc R r) hz]

end
end Ueda.Preparation
