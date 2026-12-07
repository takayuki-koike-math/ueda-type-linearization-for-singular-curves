module
public import UedaTypeLinearization.Preparation.NormalizedDivision
public import Mathlib.Topology.Compactness.Compact

/-! Uniform smallness near a compact central fibre, and the resulting
normalized analytic preparation as germs. No chosen radius or smallness
condition remains in the output theorem's hypotheses. -/
@[expose] public section
open Set Filter Metric TopologicalSpace
open scoped Topology BigOperators
namespace Ueda.Preparation
noncomputable section
open Extension BoundedHolomorphic
set_option backward.isDefEq.respectTransparency false

theorem exists_uniform_small_base (E : ℂ × ℂ → ℂ) (r : ℝ)
    (hc : ∀ y ∈ closedBall (0 : ℂ) r, ContinuousAt E (0, y))
    (hz : ∀ y ∈ closedBall (0 : ℂ) r, E (0, y) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∀ z ∈ ball (0 : ℂ) R ×ˢ closedBall (0 : ℂ) r, ‖E z‖ < ε := by
  let W : Set (ℂ × ℂ) := interior {z | ‖E z‖ < ε}
  have hw : ({0} : Set ℂ) ×ˢ closedBall (0 : ℂ) r ⊆ W := by
    rintro ⟨x, y⟩ ⟨rfl, hy⟩
    exact mem_interior_iff_mem_nhds.mpr ((hc y hy).norm.eventually_lt_const (by simpa [hz y hy] using hε))
  obtain ⟨U, V, hU, hV, h0U, hrV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : ℂ) r) isOpen_interior hw
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (h0U (mem_singleton 0)))
  exact ⟨R, hR, fun z hz => interior_subset (hUV ⟨hRU hz.1, hrV hz.2⟩)⟩

theorem normalized_preparation_germ (hA : Background.PlaneHolomorphicAnalytic)
    (F : ℂ × ℂ → ℂ) (hF : AnalyticAt ℂ F 0) (n : ℕ)
    (hc : ∀ᶠ y in 𝓝 (0 : ℂ), F (0, y) = y ^ n) :
    ∃ q : ℂ × ℂ → ℂ, ∃ c : ℂ → ℕ → ℂ,
      AnalyticAt ℂ q 0 ∧ q 0 = 1 ∧
      (∀ i, AnalyticAt ℂ (fun x => c x i) 0) ∧ (∀ i, c 0 i = 0) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ × ℂ),
        F z * q z = z.2 ^ n + ∑ i ∈ Finset.range n, c z.1 i * z.2 ^ i := by
  obtain ⟨a, ha, hfa⟩ := Metric.eventually_nhds_iff_ball.mp hF.eventually_analyticAt
  obtain ⟨b, hb, hcb⟩ := Metric.eventually_nhds_iff_ball.mp hc
  let δ := min a b
  have hδ : 0 < δ := lt_min ha hb
  have hFδ : AnalyticOnNhd ℂ F (ball 0 δ) := fun z hz => hfa z (ball_subset_ball (min_le_left _ _) hz)
  have hcδ : ∀ y ∈ ball (0 : ℂ) δ, F (0, y) = y ^ n :=
    fun y hy => hcb y (ball_subset_ball (min_le_right _ _) hy)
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
  obtain ⟨q, c, hqc, hca, hcz, he⟩ := exists_normalized_division hA hR hr n f
    (fun y hy => (hfpoint (0, y) ⟨mem_ball_self hR, hy⟩).trans
      (hcδ y (ball_subset_ball hrd.le hy))) hs
  have h0 : (0 : ℂ × ℂ) ∈ planePolydisc R r := ⟨mem_ball_self hR, mem_ball_self hr⟩
  refine ⟨q.function, c, q.analytic 0 h0, hqc 0 (mem_ball_self hr),
    fun i => hca i 0 (mem_ball_self hR), hcz, ?_⟩
  filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds h0] with z hz
  simpa only [hfpoint z hz] using he z hz

end
end Ueda.Preparation
