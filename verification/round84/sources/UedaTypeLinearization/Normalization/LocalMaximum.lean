module
public import UedaTypeLinearization.Normalization.FinitePrimitiveDiscs
public import Mathlib.Analysis.Complex.AbsMax

/-! The maximum modulus consequence at a singular curve point follows from
the constructed discs, without using the global normalization input C12. -/
@[expose] public section
open Set Metric Polynomial TopologicalSpace
open scoped Topology
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace PreparedModel
variable {s : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} (M : PreparedModel s Ω)

theorem eq_of_norm_maximum (f : ℂ × ℂ → ℂ) (hf : AnalyticOnNhd ℂ f Ω)
    (hmax : ∀ q ∈ Ω, s q = 0 → ‖f q‖ ≤ ‖f 0‖) (e : RootSpace M.family) :
    f (M.preparation.coordinateChange (rootPoint e)) = f 0 := by
  obtain ⟨j, t, ht, he⟩ := M.finite_primitive_discs_cover e
  let R := M.primitiveBranch j
  have hg : AnalyticOnNhd ℂ (fun u => f (R.parametrization u)) (ball 0 1) := by
    intro u hu
    exact (hf _ (R.parametrization_in_curve u hu).1).comp
      (f := R.parametrization) (R.parametrization_analytic u hu)
  have hm : IsMaxOn (norm ∘ (fun u => f (R.parametrization u))) (ball 0 1) 0 := by
    intro u hu
    change ‖f (R.parametrization u)‖ ≤ ‖f (R.parametrization 0)‖
    rw [R.parametrization_zero]
    exact hmax _ (R.parametrization_in_curve u hu).1 (R.parametrization_in_curve u hu).2
  have h := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hg.differentiableOn
    (mem_ball_self (by norm_num : (0 : ℝ) < 1)) hm ht
  change f (R.parametrization t) = f (R.parametrization 0) at h
  rw [R.parametrization_zero] at h
  exact he ▸ h

end PreparedModel
end
end Ueda.Normalization
