module
public import UedaTypeLinearization.Normalization.BranchZeroSet

/-! A continuous complex nth root of a holomorphic function is holomorphic.
This supplies regularity of normalization coordinate changes, including their
centers, from continuity and the explicit power projection. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace Topology
open scoped Topology
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem analyticAt_continuous_root_nonzero (g : ℂ → ℂ) (n : ℕ) (hn : 0 < n) (u : ℂ)
    (hc : ContinuousAt g u) (ha : AnalyticAt ℂ (fun z => g z ^ n) u) (h0 : g u ≠ 0) :
    AnalyticAt ℂ g u := by
  let p : ℂ → ℂ[X] := fun x => X^n - C x
  apply analyticAt_of_continuous_root p (fun z => g z ^ n) g u ha hc
  · have h : (fun z : ℂ × ℂ => (p z.1).eval z.2) = fun z => z.2^n-z.1 := by
      funext z; simp [p]
    rw [h]
    exact (analyticAt_snd.pow n).sub analyticAt_fst
  · exact Filter.Eventually.of_forall (fun z => by simp [p])
  · have h : (fun y => (p (g u ^ n)).eval y) = fun y => y^n - g u ^ n := by
      funext y; simp [p]
    rw [h]
    have hd := ((hasDerivAt_id (g u)).pow n).sub_const (g u ^ n)
    simp only [Pi.pow_apply, id_eq, mul_one] at hd
    rw [hd.deriv]
    exact mul_ne_zero (by exact_mod_cast ne_of_gt hn) (pow_ne_zero _ h0)

theorem analyticOnNhd_of_continuous_power (g : ℂ → ℂ) (n : ℕ) (hn : 0 < n)
    (U : Set ℂ) (hU : IsOpen U) (hc : ContinuousOn g U)
    (ha : AnalyticOnNhd ℂ (fun z => g z ^ n) U) : AnalyticOnNhd ℂ g U := by
  intro u hu
  have hcu := (hc u hu).continuousAt (hU.mem_nhds hu)
  by_cases h0 : g u ≠ 0
  · exact analyticAt_continuous_root_nonzero g n hn u hcu (ha u hu) h0
  rcases (ha u hu).eventually_eq_zero_or_eventually_ne_zero with hz | hne
  · have hgz : g =ᶠ[𝓝 u] (fun _ => 0) := hz.mono (fun z h => eq_zero_of_pow_eq_zero h)
    exact (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) u).congr hgz.symm
  · apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ hcu
    have hUn : ∀ᶠ z in 𝓝 u, z ∈ U := hU.mem_nhds hu
    filter_upwards [hUn.filter_mono nhdsWithin_le_nhds, hne] with z hz hzn
    have hgz : g z ≠ 0 := by
      intro he
      exact hzn (by rw [he, zero_pow (ne_of_gt hn)])
    exact (analyticAt_continuous_root_nonzero g n hn z
      ((hc z hz).continuousAt (hU.mem_nhds hz)) (ha z hz) hgz).differentiableAt

end
end Ueda.Normalization
