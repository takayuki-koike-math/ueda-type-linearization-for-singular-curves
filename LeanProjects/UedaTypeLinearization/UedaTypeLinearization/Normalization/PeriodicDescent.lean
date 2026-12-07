module
public import UedaTypeLinearization.Normalization.RamifiedRoot

/-! Holomorphic descent of any bounded periodic function from the logarithmic
half-plane, not only a single polynomial root. This will descend the elementary
symmetric functions of a monodromy orbit. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace Topology
open scoped Topology
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false

def expPeriod : ℂ := 2 * (Real.pi : ℂ) * Complex.I

theorem periodic_eq_of_exp_eq {F : ℂ → ℂ} (hp : Function.Periodic F expPeriod)
    {z w : ℂ} (h : Complex.exp z = Complex.exp w) : F z = F w := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  rw [hk]
  exact (hp.int_mul k) w

def periodicDescend (F : ℂ → ℂ) (t : ℂ) : ℂ := F (Complex.log t)

theorem periodicDescend_exp {F : ℂ → ℂ} (hp : Function.Periodic F expPeriod) (z : ℂ) :
    periodicDescend F (Complex.exp z) = F z :=
  periodic_eq_of_exp_eq hp (Complex.exp_log (Complex.exp_ne_zero z))

theorem log_mem_halfplane (t : unitPuncture) : Complex.log t.val ∈ logDomain := by
  change (Complex.log t.val).re < 0
  rw [Complex.log_re]
  exact Real.log_neg (norm_pos_iff.mpr t.property.2) t.property.1

theorem periodicDescend_continuous {F : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ F logDomain) (hp : Function.Periodic F expPeriod) :
    ContinuousOn (periodicDescend F) unitPuncture := by
  rw [continuousOn_iff_continuous_restrict]
  apply quotient_puncturedExp.continuous_iff.mpr
  have h : Continuous (fun z : logDomain => F z.val) :=
    continuousOn_iff_continuous_restrict.mp ha.continuousOn
  apply h.congr
  intro z
  exact (periodicDescend_exp hp z.val).symm

theorem periodicDescend_analytic {F : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ F logDomain) (hp : Function.Periodic F expPeriod) :
    AnalyticOnNhd ℂ (periodicDescend F) unitPuncture := by
  intro t ht
  have ht0 : t ≠ 0 := ht.2
  let g : ℂ → ℂ := fun z => Complex.log (z / t) + Complex.log t
  have hg0 : g t = Complex.log t := by simp [g, div_self ht0]
  have hga : AnalyticAt ℂ g t := by
    apply AnalyticAt.add _ analyticAt_const
    have hlog : AnalyticAt ℂ Complex.log (t / t) := by
      apply DifferentiableOn.analyticAt
        (f := Complex.log) (s := Complex.slitPlane)
        (fun z hz => (Complex.differentiableAt_log hz).differentiableWithinAt)
      exact Complex.isOpen_slitPlane.mem_nhds (by simp [div_self ht0])
    exact hlog.comp (f := fun z : ℂ => z / t)
      (show AnalyticAt ℂ (fun z : ℂ => z / t) t from analyticAt_id.div_const)
  have hcomp : AnalyticAt ℂ (fun z => F (g z)) t := by
    apply (ha (g t) ?_).comp hga
    rw [hg0]
    exact log_mem_halfplane ⟨t, ht⟩
  apply hcomp.congr
  filter_upwards [eventually_ne_nhds ht0] with z hz
  have he : Complex.exp (g z) = z := by
    change Complex.exp (Complex.log (z / t) + Complex.log t) = z
    rw [Complex.exp_add, Complex.exp_log (div_ne_zero hz ht0), Complex.exp_log ht0]
    exact div_mul_cancel₀ z ht0
  change F (g z) = F (Complex.log z)
  exact periodic_eq_of_exp_eq hp (he.trans (Complex.exp_log hz).symm)

def filledDescend (F : ℂ → ℂ) : ℂ → ℂ :=
  Function.update (periodicDescend F) 0 (limUnder (𝓝[≠] (0 : ℂ)) (periodicDescend F))

theorem filledDescend_eq (F : ℂ → ℂ) (t : ℂ) (ht : t ≠ 0) :
    filledDescend F t = periodicDescend F t := Function.update_of_ne ht _ _

theorem filledDescend_analytic {F : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ F logDomain) (hp : Function.Periodic F expPeriod)
    (B : ℝ) (hb : ∀ z ∈ logDomain, ‖F z‖ ≤ B) :
    AnalyticOnNhd ℂ (filledDescend F) (ball 0 1) := by
  have hd : DifferentiableOn ℂ (filledDescend F) (ball 0 1) := by
    apply Complex.differentiableOn_update_limUnder_of_bddAbove
      (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1)))
    · intro t ht
      exact (periodicDescend_analytic ha hp t
        ⟨mem_ball_zero_iff.mp ht.1, ht.2⟩).differentiableAt.differentiableWithinAt
    · refine ⟨B, ?_⟩
      rintro y ⟨t, ht, rfl⟩
      exact hb _ (log_mem_halfplane ⟨t, mem_ball_zero_iff.mp ht.1, ht.2⟩)
  intro t ht
  exact hd.analyticAt (isOpen_ball.mem_nhds ht)

end
end Ueda.Normalization
