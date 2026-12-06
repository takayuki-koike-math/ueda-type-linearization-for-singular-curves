module
public import UedaTypeLinearization.Preparation.BoundedTaylorDivision

/-! Extraction of a distinguished polynomial from the fixed point on the
actual bounded-holomorphic Banach algebra. -/
@[expose] public section
open Set Filter Metric TopologicalSpace
open scoped Topology BigOperators
namespace Ueda.Preparation
noncomputable section
open Extension BoundedHolomorphic
set_option backward.isDefEq.respectTransparency false

theorem tail_center_zero (hA : Background.PlaneHolomorphicAnalytic)
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (f : Hol R r)
    (hz : ∀ y ∈ ball (0 : ℂ) r, f.function (0, y) = 0) (n : ℕ)
    {y : ℂ} (hy : y ∈ ball 0 r) : (ySlope^[n] f.function) (0, y) = 0 := by
  have hh := norm_iterate_dslope_le hr (hol_slice_analytic f (mem_ball_self hR))
    (M := 0) (fun y hy => by rw [hz y hy, norm_zero]) n y hy
  rw [← iterate_ySlope_slice n f.function 0] at hh
  exact norm_le_zero_iff.mp (by simpa only [mul_zero] using hh)

def tailCoefficient {R r : ℝ} (f : Hol R r) (i : ℕ) (x : ℂ) : ℂ :=
  (ySlope^[i] f.function) (x, 0)

theorem tailCoefficient_analytic (hA : Background.PlaneHolomorphicAnalytic)
    {R r : ℝ} (hr : 0 < r) (f : Hol R r) (i : ℕ) :
    AnalyticOnNhd ℂ (tailCoefficient f i) (ball 0 R) :=
  (analyticOnNhd_iterate_ySlope hA hr f.analytic i).comp
    (analyticOnNhd_id.prod analyticOnNhd_const) (fun x hx => ⟨hx, mem_ball_self hr⟩)

theorem remainder_polynomial (hA : Background.PlaneHolomorphicAnalytic)
    {R r : ℝ} (hr : 0 < r) (n : ℕ) (f : Hol R r)
    (hf : tailOperator hA hr n f = 0) {z : ℂ × ℂ} (hz : z ∈ planePolydisc R r) :
    f.function z = ∑ i ∈ Finset.range n, tailCoefficient f i z.1 * z.2 ^ i := by
  have he := finite_taylor_identity f.function n z
  have ht := tailOperator_apply hA hr n f hz
  rw [hf, function_zero hz] at ht
  simpa only [← ht, mul_zero, add_zero, tailCoefficient] using he

theorem exists_normalized_division (hA : Background.PlaneHolomorphicAnalytic)
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (n : ℕ) (F : Hol R r)
    (hc : ∀ y ∈ ball (0 : ℂ) r, F.function (0, y) = y ^ n)
    (hs : (2 / r) ^ n * ‖yCoordinate hr ^ n - F‖ < 1) :
    ∃ q : Hol R r, ∃ c : ℂ → ℕ → ℂ,
      (∀ y ∈ ball (0 : ℂ) r, q.function (0, y) = 1) ∧
      (∀ i, AnalyticOnNhd ℂ (fun x => c x i) (ball 0 R)) ∧
      (∀ i, c 0 i = 0) ∧
      ∀ z ∈ planePolydisc R r,
        F.function z * q.function z = z.2 ^ n + ∑ i ∈ Finset.range n, c z.1 i * z.2 ^ i := by
  letI := boundedHolomorphicComplete hA (polydisc R r)
  let Q := tailOperator hA (R := R) hr n
  let m : Hol R r := yCoordinate hr ^ n
  let e : Hol R r := m - F
  have hs' : ‖Q‖ * ‖e‖ < 1 :=
    (mul_le_mul_of_nonneg_right (norm_tailOperator_le hA hr n) (norm_nonneg _)).trans_lt hs
  have hm : ∀ f : Hol R r, Q (m * f) = f := tailOperator_mul_pow hA hr n
  have hm1 : Q m = 1 := by simpa only [mul_one] using hm 1
  obtain ⟨q, hq, _⟩ := exists_unique_affine_fixedPoint Q e (1 : Hol R r) hs'
  have hec : ∀ y ∈ ball (0 : ℂ) r, e.function (0, y) = 0 := by
    intro y hy
    have hz : (0, y) ∈ planePolydisc R r := ⟨mem_ball_self hR, hy⟩
    simp only [e, m, function_sub (U := polydisc R r) _ _ hz,
      function_pow (U := polydisc R r) _ _ hz, yCoordinate_apply hr hz, hc y hy, sub_self]
  have hqc : ∀ y ∈ ball (0 : ℂ) r, q.function (0, y) = 1 := by
    intro y hy
    have hz : (0, y) ∈ planePolydisc R r := ⟨mem_ball_self hR, hy⟩
    have hzero := tail_center_zero hA hR hr (e * q) (fun t ht => by
      rw [function_mul _ _ (show (0, t) ∈ polydisc R r from ⟨mem_ball_self hR, ht⟩),
        hec t ht, zero_mul]) n hy
    have hh := congrArg (fun f : Hol R r => f.function (0, y)) hq
    rw [function_add _ _ hz, function_one hz, tailOperator_apply hA hr n _ hz, hzero, add_zero] at hh
    exact hh
  let a : Hol R r := m - F * q
  have hQa : Q a = 0 := by
    have hF : F = m - e := by dsimp [e]; abel
    change Q (m - F * q) = 0
    rw [hF, sub_mul, map_sub, map_sub, hm1, hm]
    calc
      1 - (q - Q (e * q)) = 1 + Q (e * q) - q := by abel
      _ = 0 := sub_eq_zero.mpr hq.symm
  have hac : ∀ y ∈ ball (0 : ℂ) r, a.function (0, y) = 0 := by
    intro y hy
    have hz : (0, y) ∈ planePolydisc R r := ⟨mem_ball_self hR, hy⟩
    simp only [a, m, function_sub (U := polydisc R r) _ _ hz,
      function_mul (U := polydisc R r) _ _ hz,
      function_pow (U := polydisc R r) _ _ hz, yCoordinate_apply hr hz,
      hc y hy, hqc y hy, mul_one, sub_self]
  refine ⟨q, fun x i => -tailCoefficient a i x, hqc,
    fun i => (tailCoefficient_analytic hA hr a i).neg, ?_, ?_⟩
  · intro i
    change -tailCoefficient a i 0 = 0
    rw [show tailCoefficient a i 0 = 0 from tail_center_zero hA hR hr a hac i (mem_ball_self hr), neg_zero]
  · intro z hz
    have ha := remainder_polynomial hA hr n a hQa hz
    have he : a.function z = z.2 ^ n - F.function z * q.function z := by
      simp only [a, m, function_sub (U := polydisc R r) _ _ hz,
        function_mul (U := polydisc R r) _ _ hz,
        function_pow (U := polydisc R r) _ _ hz, yCoordinate_apply hr hz]
    rw [he] at ha
    simp only [neg_mul, Finset.sum_neg_distrib]
    linear_combination -ha

end
end Ueda.Preparation
