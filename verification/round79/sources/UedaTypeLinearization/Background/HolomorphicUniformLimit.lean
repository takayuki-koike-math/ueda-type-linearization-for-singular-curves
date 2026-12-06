module
public import UedaTypeLinearization.Background.MontelEquicontinuity
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! Locally uniform limits of complex smooth maps into a Banach space.
Schwarz estimates control derivative differences; induction gives all
finite orders of differentiability. No complex-analysis premise is used. -/
@[expose] public section
open Set Filter Metric
open scoped Topology ContDiff
namespace Ueda
noncomputable section
universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem holomorphic_uniform_limit_fderiv_ball
    {f : ℕ → E → F} {g : E → F} {x : E} {r : ℝ} (hr : 0 < r)
    (hf : ∀ n, DifferentiableOn ℂ (f n) (ball x r))
    (hlim : TendstoUniformlyOn f g atTop (ball x r)) :
    DifferentiableOn ℂ g (ball x (r / 2)) ∧
      TendstoUniformlyOn (fun n => fderiv ℂ (f n)) (fderiv ℂ g) atTop (ball x (r / 2)) := by
  have hc : UniformCauchySeqOn (fun n => fderiv ℂ (f n)) atTop (ball x (r / 2)) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hlim.uniformCauchySeqOn
      (ε * r / 8) (by positivity)
    refine ⟨N, ?_⟩
    intro m hm n hn y hy
    have hsub : ball y (r / 2) ⊆ ball x r := by
      intro z hz
      have ht := dist_triangle z y x
      simp only [mem_ball] at hy hz ⊢
      linarith
    have hdy := (hf m).differentiableAt (isOpen_ball.mem_nhds (hsub (mem_ball_self (half_pos hr))))
    have hey := (hf n).differentiableAt (isOpen_ball.mem_nhds (hsub (mem_ball_self (half_pos hr))))
    have he := Complex.norm_fderiv_le_div_of_mapsTo_ball
      (((hf m).sub (hf n)).mono hsub) (R₂ := 2 * (ε * r / 8)) (by
        intro z hz
        change dist (f m z - f n z) (f m y - f n y) ≤ 2 * (ε * r / 8)
        calc
          _ ≤ ‖f m z - f n z‖ + ‖f m y - f n y‖ := dist_le_norm_add_norm _ _
          _ ≤ _ := by
            have hz' := hN m hm n hn z (hsub hz)
            have hy' := hN m hm n hn y (hsub (mem_ball_self (half_pos hr)))
            rw [dist_eq_norm] at hz' hy'
            linarith) (half_pos hr)
    rw [fderiv_sub hdy hey] at he
    rw [dist_eq_norm]
    apply he.trans_lt
    field_simp
    nlinarith
  have hex : ∀ y : E, ∃ a : E →L[ℂ] F,
      y ∈ ball x (r / 2) → Tendsto (fun n => fderiv ℂ (f n) y) atTop (𝓝 a) := by
    intro y
    by_cases hy : y ∈ ball x (r / 2)
    · obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (hc.cauchySeq hy)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => (hy h).elim⟩
  choose a ha using hex
  have hla := hc.tendstoUniformlyOn_of_tendsto ha
  have hsub : ball x (r / 2) ⊆ ball x r := ball_subset_ball (by linarith)
  have hd : ∀ y ∈ ball x (r / 2), HasFDerivAt g (a y) y := by
    intro y hy
    exact hasFDerivAt_of_tendsto_locally_uniformly_on' isOpen_ball
      hla.tendstoLocallyUniformlyOn (fun n => (hf n).mono hsub)
      (fun z hz => hlim.tendsto_at (hsub hz)) hy
  refine ⟨fun y hy => (hd y hy).differentiableAt.differentiableWithinAt, ?_⟩
  exact hla.congr_right (fun y hy => (hd y hy).fderiv.symm)

theorem holomorphic_locally_uniform_limit_fderiv [ProperSpace E]
    {U : Set E} (hU : IsOpen U) {f : ℕ → E → F} {g : E → F}
    (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (hlim : TendstoLocallyUniformlyOn f g atTop U) :
    DifferentiableOn ℂ g U ∧
      TendstoLocallyUniformlyOn (fun n => fderiv ℂ (f n)) (fderiv ℂ g) atTop U := by
  have hlocal : ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧
      DifferentiableOn ℂ g (ball x r) ∧
      TendstoUniformlyOn (fun n => fderiv ℂ (f n)) (fderiv ℂ g) atTop (ball x r) := by
    intro x hx
    obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
    have hclosed : closedBall x (R / 2) ⊆ U := by
      apply Subset.trans ?_ hRU
      exact closedBall_subset_ball (by linarith)
    have hlu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hlim
      (closedBall x (R / 2)) hclosed (isCompact_closedBall _ _)
    have h := holomorphic_uniform_limit_fderiv_ball (half_pos hR)
      (fun n => (hf n).mono (ball_subset_closedBall.trans hclosed))
      (hlu.mono ball_subset_closedBall)
    exact ⟨R / 2 / 2, by positivity, h⟩
  constructor
  · intro x hx
    obtain ⟨r, hr, hd, _⟩ := hlocal x hx
    exact (hd.differentiableAt (ball_mem_nhds x hr)).differentiableWithinAt
  · intro v hv x hx
    obtain ⟨r, hr, _, hl⟩ := hlocal x hx
    exact ⟨ball x r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr), hl v hv⟩

theorem holomorphic_locally_uniform_limit_contDiff_nat [ProperSpace E]
    (m : ℕ) {U : Set E} (hU : IsOpen U) {f : ℕ → E → F} {g : E → F}
    (hf : ∀ n, ContDiffOn ℂ ∞ (f n) U)
    (hlim : TendstoLocallyUniformlyOn f g atTop U) : ContDiffOn ℂ m g U := by
  induction m generalizing F with
  | zero =>
    exact contDiffOn_zero.mpr
      (holomorphic_locally_uniform_limit_fderiv hU
        (fun n => (hf n).differentiableOn (by simp)) hlim).1.continuousOn
  | succ m ih =>
    have h := holomorphic_locally_uniform_limit_fderiv hU
      (fun n => (hf n).differentiableOn (by simp)) hlim
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨h.1, by simp, ?_⟩
    exact ih (fun n => (contDiffOn_infty_iff_fderiv_of_isOpen hU).mp (hf n) |>.2) h.2

theorem holomorphic_locally_uniform_limit_contDiff [ProperSpace E]
    {U : Set E} (hU : IsOpen U) {f : ℕ → E → F} {g : E → F}
    (hf : ∀ n, ContDiffOn ℂ ∞ (f n) U)
    (hlim : TendstoLocallyUniformlyOn f g atTop U) : ContDiffOn ℂ ∞ g U :=
  contDiffOn_infty.mpr (fun m => holomorphic_locally_uniform_limit_contDiff_nat m hU hf hlim)

end
end Ueda
