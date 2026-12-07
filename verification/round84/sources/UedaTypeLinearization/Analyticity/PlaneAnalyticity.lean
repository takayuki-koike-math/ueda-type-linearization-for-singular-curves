module
public import UedaTypeLinearization.Analyticity.DoubleCauchyKernel
public import UedaTypeLinearization.Background.ReducedCurveGeometry

/-! Two-dimensional holomorphic analyticity, derived from the one-variable
Cauchy formula and the analytic inverse map in a Banach algebra. This proves
the original C04 proposition without any background assumption. -/
@[expose] public section
noncomputable section
open Set Metric Complex Filter
open scoped Topology ContDiff
namespace Ueda.Analyticity

theorem sphere_ne_of_mem_ball {c z : ℂ} {R : ℝ} (hz : z ∈ ball c R)
    (t : sphere c R) : (t : ℂ) ≠ z := by
  intro he
  have hs : dist (t : ℂ) c = R := t.property
  rw [he] at hs
  exact (ne_of_lt hz) hs

theorem analyticOnNhd_polydisc_of_differentiableOn
    {D : Set (ℂ × ℂ)} (hD : IsOpen D) {f : ℂ × ℂ → ℂ}
    (hf : DifferentiableOn ℂ f D) (c d : ℂ) (R S : ℝ) (hR : 0 < R) (hS : 0 < S)
    (hsub : closedBall c R ×ˢ closedBall d S ⊆ D) :
    AnalyticOnNhd ℂ f (ball c R ×ˢ ball d S) := by
  let T := sphere c R × sphere d S
  let a : C(T, ℂ) := ⟨fun t => t.1.val, continuous_subtype_val.comp continuous_fst⟩
  let b : C(T, ℂ) := ⟨fun t => t.2.val, continuous_subtype_val.comp continuous_snd⟩
  let g : C(T, ℂ) := ⟨fun t => f (t.1.val, t.2.val),
    hf.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      (fun t => hsub ⟨sphere_subset_closedBall t.1.property,
        sphere_subset_closedBall t.2.property⟩)⟩
  let L := doubleCircleFunctional c d R S hR.le hS.le
  let k : ℂ := 2 * Real.pi * I
  have hk : k ≠ 0 := by simp [k, Real.pi_ne_zero, I_ne_zero]
  have cauchy₂ (x : ℂ) (hx : x ∈ closedBall c R) (w : ℂ) (hw : w ∈ ball d S) :
      (∮ y in C(d, S), (y - w)⁻¹ • f (x, y)) = k * f (x, w) := by
    apply circleIntegral_sub_inv_smul_of_differentiable_on_off_countable countable_empty hw
    · exact hf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y hy => hsub ⟨hx, hy⟩)
    · intro y hy
      exact (hf.differentiableAt (hD.mem_nhds (hsub ⟨hx, ball_subset_closedBall hy.1⟩))).comp
        y ((differentiableAt_const x).prodMk differentiableAt_id)
  have cauchy₁ (y : ℂ) (hy : y ∈ closedBall d S) (w : ℂ) (hw : w ∈ ball c R) :
      (∮ x in C(c, R), (x - w)⁻¹ • f (x, y)) = k * f (w, y) := by
    apply circleIntegral_sub_inv_smul_of_differentiable_on_off_countable countable_empty hw
    · exact hf.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx => hsub ⟨hx, hy⟩)
    · intro x hx
      exact (hf.differentiableAt (hD.mem_nhds (hsub ⟨ball_subset_closedBall hx.1, hy⟩))).comp
        x (differentiableAt_id.prodMk (differentiableAt_const y))
  have heq (z : ℂ × ℂ) (hz : z ∈ ball c R ×ˢ ball d S) :
      L (doubleKernel a b g z) = k * (k * f z) := by
    have ha : ∀ t, a t ≠ z.1 := fun t => sphere_ne_of_mem_ball hz.1 t.1
    have hb : ∀ t, b t ≠ z.2 := fun t => sphere_ne_of_mem_ball hz.2 t.2
    have hi (x : sphere c R) :
        circleFunctional d S hS.le ((doubleKernel a b g z).curry x) =
          (x.val - z.1)⁻¹ * (k * f (x.val, z.2)) := by
      rw [circleFunctional_eq d S hS.le _
        (fun y => (x.val - z.1)⁻¹ • ((y - z.2)⁻¹ • f (x.val, y))) (by
          intro y hy
          change doubleKernel a b g z (x, ⟨y, hy⟩) = _
          rw [doubleKernel_apply a b g z ha hb]
          change (x.val - z.1)⁻¹ * (y - z.2)⁻¹ * f (x.val, y) = _
          simp only [smul_eq_mul, mul_assoc])]
      rw [circleIntegral.integral_smul, cauchy₂ x.val (sphere_subset_closedBall x.property) z.2 hz.2]
      rfl
    change circleFunctional c R hR.le _ = _
    rw [circleFunctional_eq c R hR.le _
      (fun x => k • ((x - z.1)⁻¹ • f (x, z.2))) (by
        intro x hx
        change circleFunctional d S hS.le ((doubleKernel a b g z).curry ⟨x, hx⟩) = _
        rw [hi]
        simp only [smul_eq_mul]
        ring)]
    rw [circleIntegral.integral_smul, cauchy₁ z.2 (ball_subset_closedBall hz.2) z.1 hz.1]
    rfl
  intro z hz
  have ha : ∀ t, a t ≠ z.1 := fun t => sphere_ne_of_mem_ball hz.1 t.1
  have hb : ∀ t, b t ≠ z.2 := fun t => sphere_ne_of_mem_ball hz.2 t.2
  have hG : AnalyticAt ℂ (fun w => k⁻¹ * (k⁻¹ * L (doubleKernel a b g w))) z :=
    analyticAt_const.mul (analyticAt_const.mul
      ((L.analyticAt _).comp_of_eq (analyticAt_doubleKernel a b g z ha hb) rfl))
  apply hG.congr
  filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds hz] with w hw
  rw [heq w hw]
  simp [hk]

theorem analyticOnNhd_of_differentiableOn_plane
    {D : Set (ℂ × ℂ)} (hD : IsOpen D) {f : ℂ × ℂ → ℂ}
    (hf : DifferentiableOn ℂ f D) : AnalyticOnNhd ℂ f D := by
  intro z hz
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds hz)
  have hs : closedBall z.1 (r / 2) ×ˢ closedBall z.2 (r / 2) ⊆ D := by
    intro w hw
    apply hball
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_le_of_lt hw.1 (by linarith), lt_of_le_of_lt hw.2 (by linarith)⟩
  exact analyticOnNhd_polydisc_of_differentiableOn hD hf z.1 z.2 (r / 2) (r / 2)
    (by positivity) (by positivity) hs z ⟨mem_ball_self (by positivity), mem_ball_self (by positivity)⟩

end Ueda.Analyticity

namespace Ueda.Background
/-- Original C04, with no external analytic or geometric input. -/
theorem planeHolomorphicAnalytic_proved : PlaneHolomorphicAnalytic := by
  intro V hV f hf
  exact Analyticity.analyticOnNhd_of_differentiableOn_plane hV (hf.differentiableOn (by simp))
end Ueda.Background
