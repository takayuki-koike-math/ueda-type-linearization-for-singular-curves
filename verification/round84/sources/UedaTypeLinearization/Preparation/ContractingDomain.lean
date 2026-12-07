module
public import UedaTypeLinearization.Preparation.CompactShrinking

/-! Choose a contracting polydisc inside an arbitrarily prescribed ball.
The smallness estimate is constructed from vanishing on the central fibre. -/
@[expose] public section
open Set Filter Metric TopologicalSpace
open scoped Topology
namespace Ueda.Preparation
noncomputable section
open Extension BoundedHolomorphic
set_option backward.isDefEq.respectTransparency false

theorem exists_contracting_polydisc
    (F : ℂ × ℂ → ℂ) (hF : AnalyticAt ℂ F 0) (n : ℕ)
    (hc : ∀ᶠ y in 𝓝 (0 : ℂ), F (0, y) = y ^ n) (D : ℝ) (hD : 0 < D) :
    ∃ (R : ℝ) (_hR : 0 < R) (r : ℝ) (hr : 0 < r) (f : Hol R r),
      planePolydisc R r ⊆ ball (0 : ℂ × ℂ) D ∧
      (∀ z ∈ planePolydisc R r, f.function z = F z) ∧
      (2 / r) ^ n * ‖yCoordinate hr ^ n - f‖ < 1 := by
  obtain ⟨a, ha, hfa⟩ := Metric.eventually_nhds_iff_ball.mp hF.eventually_analyticAt
  obtain ⟨b, hb, hcb⟩ := Metric.eventually_nhds_iff_ball.mp hc
  let δ := min (min a b) D
  have hδ : 0 < δ := lt_min (lt_min ha hb) hD
  have hFδ : AnalyticOnNhd ℂ F (ball 0 δ) := fun z hz => hfa z (ball_subset_ball ((min_le_left _ _).trans (min_le_left a b)) hz)
  have hcδ : ∀ y ∈ ball (0 : ℂ) δ, F (0, y) = y ^ n :=
    fun y hy => hcb y (ball_subset_ball ((min_le_left _ _).trans (min_le_right a b)) hy)
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  have hrd : r < δ := half_lt_self hδ
  let E : ℂ × ℂ → ℂ := fun z => z.2 ^ n - F z
  have hmem (y : ℂ) (hy : y ∈ closedBall 0 r) : (0, y) ∈ ball (0 : ℂ × ℂ) δ := by
    rw [mem_ball, dist_zero_right, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg y)]
    exact (mem_closedBall_zero_iff.mp hy).trans_lt hrd
  have hEc : ∀ y ∈ closedBall (0 : ℂ) r, ContinuousAt E (0, y) :=
    fun y hy => (continuous_snd.pow n).continuousAt.sub (hFδ _ (hmem y hy)).continuousAt
  have hEz : ∀ y ∈ closedBall (0 : ℂ) r, E (0, y) = 0 := by
    intro y hy
    simp only [E, hcδ y (closedBall_subset_ball hrd hy), sub_self]
  let K : ℝ := (2 / r) ^ n
  have hK : 0 < K := pow_pos (div_pos (by norm_num) hr) _
  let ε : ℝ := (1 / 2) / K
  have hε : 0 < ε := div_pos (by norm_num) hK
  obtain ⟨d, hd, hEd⟩ := exists_uniform_small_base E r hEc hEz hε
  let R := min d (δ / 2)
  have hR : 0 < R := lt_min hd (half_pos hδ)
  have hpoly : planePolydisc R r ⊆ ball (0 : ℂ × ℂ) δ := by
    intro z hz
    rw [mem_ball, dist_zero_right, Prod.norm_def]
    exact max_lt ((mem_ball_zero_iff.mp hz.1).trans_le (min_le_right _ _) |>.trans hrd)
      ((mem_ball_zero_iff.mp hz.2).trans hrd)
  have hER : ∀ z ∈ planePolydisc R r, ‖E z‖ ≤ ε := by
    intro z hz
    exact (hEd z ⟨ball_subset_ball (min_le_left _ _) hz.1, ball_subset_closedBall hz.2⟩).le
  have hbound : ∀ z ∈ planePolydisc R r, ‖F z‖ ≤ r ^ n + ε := by
    intro z hz
    have he : F z = z.2 ^ n - E z := by dsimp [E]; ring
    rw [he]
    apply (norm_sub_le _ _).trans
    rw [norm_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz.2).le n) (hER z hz)
  let f : Hol R r := ofFun F (hFδ.mono hpoly) (r ^ n + ε) hbound
  have hfpoint (z : ℂ × ℂ) (hz : z ∈ planePolydisc R r) : f.function z = F z :=
    ofFun_apply _ _ _ _ hz
  have heNorm : ‖yCoordinate hr ^ n - f‖ ≤ ε := by
    change ‖(yCoordinate hr ^ n - f).val‖ ≤ ε
    apply (BoundedContinuousFunction.norm_le hε.le).mpr
    intro z
    have hz : (z : ℂ × ℂ) ∈ planePolydisc R r := z.property
    rw [← function_apply (yCoordinate hr ^ n - f) z,
      function_sub (U := polydisc R r) _ _ hz, function_pow (U := polydisc R r) _ _ hz,
      yCoordinate_apply hr hz, hfpoint z hz]
    exact hER z hz
  have hs : (2 / r) ^ n * ‖yCoordinate hr ^ n - f‖ < 1 := by
    calc
      _ ≤ K * ε := mul_le_mul_of_nonneg_left heNorm hK.le
      _ = 1 / 2 := by dsimp [ε]; field_simp
      _ < 1 := by norm_num
  exact ⟨R, hR, r, hr, f,
    hpoly.trans (ball_subset_ball (min_le_right _ _)), hfpoint, hs⟩

end
end Ueda.Preparation
