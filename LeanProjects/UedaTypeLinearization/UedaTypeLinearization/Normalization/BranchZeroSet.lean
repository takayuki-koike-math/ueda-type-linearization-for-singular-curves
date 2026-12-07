module
public import UedaTypeLinearization.Normalization.OrbitEquation

/-! The orbit equation cuts out the branch including its center. No new
normalization or algebraic factorization assumption is used. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace Topology
open scoped Topology BigOperators
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace PreparedModel.LogRoot
variable {s : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} {M : PreparedModel s Ω} (R : M.LogRoot)

def rawParametrization (t : ℂ) : ℂ × ℂ := ((M.radius : ℂ)*t^R.period, R.extension t)

theorem rawParametrization_analytic : AnalyticOnNhd ℂ R.rawParametrization (ball 0 1) :=
  fun t ht => (analyticAt_const.mul (analyticAt_id.pow R.period)).prod (R.extension_analytic t ht)

theorem rawParametrization_zero : R.rawParametrization 0 = 0 := by
  simp [rawParametrization, R.extension_zero, zero_pow (ne_of_gt R.period_pos)]

theorem branchEquation_parametrization_puncture (t : unitPuncture) :
    R.branchEquation (R.rawParametrization t.val) = 0 := by
  let e := R.rootMap ⟨t.val, mem_ball_zero_iff.mpr t.property.1⟩
  exact (R.branchEquation_root_iff e (R.ramified_base t).2).mpr ⟨_, rfl⟩

theorem branchEquation_zero : R.branchEquation 0 = 0 := by
  let F : ℂ → ℂ := fun t => R.branchEquation (R.rawParametrization t)
  have h0 : (0 : ℂ) ∈ ball 0 (1 : ℝ) := mem_ball_self (by norm_num)
  have hc : ContinuousAt F 0 := by
    exact ((R.branchEquation_analytic (R.rawParametrization 0) (by
      rw [R.rawParametrization_zero]
      exact mem_ball_self M.radius_pos)).comp
        (f := R.rawParametrization) (R.rawParametrization_analytic 0 h0)).continuousAt
  have he : F =ᶠ[𝓝[≠] (0 : ℂ)] (fun _ => 0) := by
    have hb : ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ ball 0 (1 : ℝ) := isOpen_ball.mem_nhds h0
    filter_upwards [hb.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht ht0
    exact R.branchEquation_parametrization_puncture ⟨t, mem_ball_zero_iff.mp ht, ht0⟩
  have hz : F 0 = 0 := tendsto_nhds_unique_of_eventuallyEq
    (hc.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds he
  simpa only [F, R.rawParametrization_zero] using hz

theorem branchEquation_root_iff_all (e : RootSpace M.family) :
    R.branchEquation (rootPoint e) = 0 ↔ e ∈ Set.range R.rootMap := by
  by_cases h : e.val.1.val = 0
  · have he : e = M.origin := M.central_fibre e (Subtype.ext h)
    subst e
    have hp : rootPoint M.origin = 0 := rfl
    rw [hp]
    exact iff_of_true R.branchEquation_zero ⟨_, R.rootMap_zero⟩
  · exact R.branchEquation_root_iff e h

theorem branchEquation_parametrization (t : ℂ) (ht : t ∈ ball 0 1) :
    R.branchEquation (R.rawParametrization t) = 0 :=
  (R.branchEquation_root_iff_all (R.rootMap ⟨t, ht⟩)).mpr ⟨_, rfl⟩

end PreparedModel.LogRoot
end
end Ueda.Normalization
