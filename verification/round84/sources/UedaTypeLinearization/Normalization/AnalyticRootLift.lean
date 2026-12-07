module
public import UedaTypeLinearization.Normalization.PreparedModel
public import Mathlib.Topology.Homotopy.Lifting

/-! Continuous simple-root lifts are holomorphic. The root is not assumed
analytic: this follows from the proved analytic inverse-function theorem. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace
open scoped Topology
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Extension

theorem analyticAt_of_continuous_root (p : ℂ → ℂ[X]) (f g : ℂ → ℂ) (u : ℂ)
    (hf : AnalyticAt ℂ f u) (hg : ContinuousAt g u)
    (hp : AnalyticAt ℂ (fun z : ℂ × ℂ => (p z.1).eval z.2) (f u, g u))
    (hroot : ∀ᶠ x in 𝓝 u, (p (f x)).eval (g x) = 0)
    (hd : deriv (fun y => (p (f u)).eval y) (g u) ≠ 0) : AnalyticAt ℂ g u := by
  have hu : (p (f u)).eval (g u) = 0 := hroot.self_of_nhds
  obtain ⟨Q⟩ := exists_transverseInverseBranch
    (fun z : ℂ × ℂ => (p z.1).eval z.2) univ isOpen_univ (f u, g u)
    (mem_univ _) hp hu hd
  have hm : ∀ᶠ x in 𝓝 u, (f x, g x) ∈ Q.source :=
    (hf.continuousAt.prodMk hg).preimage_mem_nhds
      (Q.isOpen_source.mem_nhds Q.center_mem_source)
  have he : g =ᶠ[𝓝 u] (fun x => Q.Y (f x, 0)) := by
    filter_upwards [hm, hroot] with x hx hr
    have h := Q.chart.left_inv hx.1
    rw [Q.chart_eq] at h
    change Q.chart.symm (f x, (p (f x)).eval (g x)) = (f x, g x) at h
    rw [hr] at h
    exact (congrArg Prod.snd h).symm
  have ha : AnalyticAt ℂ (fun x => Q.Y (f x, 0)) u :=
    (Q.analyticOnNhd_Y (f u, 0)
      ⟨mem_ball_self Q.horizontal_pos, mem_ball_self Q.transverse_pos⟩).comp
      (f := fun x : ℂ => (f x, (0 : ℂ)))
      (hf.prod analyticAt_const)
  exact ha.congr he.symm

namespace PreparedModel
variable {s : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} (M : PreparedModel s Ω)

theorem analytic_root_lift (U : Set ℂ) (hU : IsOpen U) (f g : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f U) (hg : ContinuousOn g U)
    (hbase : ∀ x ∈ U, f x ∈ ball 0 M.radius ∧ f x ≠ 0)
    (hroot : ∀ x ∈ U,
      (coefficientPolynomial M.preparation.coefficient (M.preparation.degree + 1) (f x)).eval (g x) = 0) :
    AnalyticOnNhd ℂ g U := by
  intro u hu
  apply analyticAt_of_continuous_root _ f g u (hf u hu)
    ((hg u hu).continuousAt (hU.mem_nhds hu))
  · exact analyticOnNhd_coefficientPolynomial_plane _ _ M.radius (‖g u‖ + 1)
      M.coefficient_analytic (f u, g u)
      ⟨(hbase u hu).1, mem_ball_zero_iff.mpr (lt_add_one _)⟩
  · filter_upwards [hU.mem_nhds hu] with x hx
    exact hroot x hx
  · rw [Polynomial.deriv]
    exact derivative_eval_ne_zero_of_separable
      (M.separable (f u) (ball_subset_closedBall (hbase u hu).1) (hbase u hu).2) (hroot u hu)

end PreparedModel
end
end Ueda.Normalization
