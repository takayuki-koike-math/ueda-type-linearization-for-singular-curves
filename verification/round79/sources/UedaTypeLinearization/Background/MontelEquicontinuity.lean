module
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Tactic

/-! The quantitative local step toward C11. The several-variable Schwarz
estimate in mathlib supplies the Cauchy-type control; no Montel assumption
is used. A uniform bound on an open set implies equicontinuity there. -/

@[expose] public section
open Set Filter Metric
open scoped Topology
namespace Ueda
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem bounded_holomorphic_ball_dist_le
    {f : E → ℂ} {x y : E} {r M : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball x r))
    (hb : ∀ z ∈ ball x r, ‖f z‖ ≤ M) (hy : y ∈ ball x r) :
    dist (f y) (f x) ≤ (2 * M / r) * dist y x := by
  apply Complex.dist_le_div_mul_dist_of_mapsTo_ball hf ?_ hy
  intro z hz
  change dist (f z) (f x) ≤ 2 * M
  calc
    dist (f z) (f x) ≤ ‖f z‖ + ‖f x‖ := dist_le_norm_add_norm _ _
    _ ≤ 2 * M := by linarith [hb z hz, hb x (mem_ball_self hr)]

theorem bounded_holomorphic_fderiv_le
    {f : E → ℂ} {x : E} {r M : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball x r))
    (hb : ∀ z ∈ ball x r, ‖f z‖ ≤ M) :
    ‖fderiv ℂ f x‖ ≤ 2 * M / r := by
  apply Complex.norm_fderiv_le_div_of_mapsTo_ball hf ?_ hr
  intro z hz
  change dist (f z) (f x) ≤ 2 * M
  exact (dist_le_norm_add_norm _ _).trans (by linarith [hb z hz, hb x (mem_ball_self hr)])

theorem bounded_holomorphic_equicontinuousAt
    {ι : Type*} (U : Set E) (hU : IsOpen U) (f : ι → E → ℂ)
    (hf : ∀ i, DifferentiableOn ℂ (f i) U) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ i z, z ∈ U → ‖f i z‖ ≤ M) {x : E} (hx : x ∈ U) :
    EquicontinuousAt f x := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let A : ℝ := 2 * M / r
  have hA : 0 ≤ A := div_nonneg (mul_nonneg (by norm_num) hM) hr.le
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  refine ⟨min r (ε / (A + 1)), lt_min hr (div_pos hε (by linarith)), ?_⟩
  intro y hy i
  have hyr : y ∈ ball x r := lt_of_lt_of_le hy (min_le_left _ _)
  have hyε : dist y x < ε / (A + 1) := lt_of_lt_of_le hy (min_le_right _ _)
  rw [dist_comm (f i x)]
  calc
    dist (f i y) (f i x) ≤ A * dist y x :=
      bounded_holomorphic_ball_dist_le hr ((hf i).mono hrU) (fun z hz => hb i z (hrU hz)) hyr
    _ ≤ (A + 1) * dist y x := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < ε := by
      have he := (lt_div_iff₀ (show 0 < A + 1 by linarith)).mp hyε
      simpa only [mul_comm] using he

end
end Ueda
