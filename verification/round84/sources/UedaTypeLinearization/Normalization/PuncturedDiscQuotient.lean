module
public import UedaTypeLinearization.Normalization.LogarithmicRoots

/-! The punctured unit disc is the quotient of the left half-plane by exp.
This lets periodic holomorphic roots descend without a global logarithm. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace Topology
open scoped Topology
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false

def unitPuncture : Opens ℂ :=
  ⟨{z | ‖z‖ < 1 ∧ z ≠ 0},
    (isOpen_lt continuous_norm continuous_const).inter isClosed_singleton.isOpen_compl⟩

def puncturedExp : logDomain → unitPuncture := fun z => ⟨Complex.exp z.val, by
  refine ⟨?_, Complex.exp_ne_zero z.val⟩
  rw [Complex.norm_exp]
  simpa using Real.exp_lt_exp.mpr z.property⟩

theorem continuous_puncturedExp : Continuous puncturedExp :=
  (Complex.continuous_exp.comp continuous_subtype_val).subtype_mk _

theorem isOpenMap_puncturedExp : IsOpenMap puncturedExp :=
  (Complex.isOpenMap_exp.comp logDomain.isOpen.isOpenMap_subtypeVal).subtype_mk _

theorem surjective_puncturedExp : Function.Surjective puncturedExp := by
  intro t
  have hlog : (Complex.log t.val).re < 0 := by
    rw [Complex.log_re]
    exact Real.log_neg (norm_pos_iff.mpr t.property.2) t.property.1
  exact ⟨⟨Complex.log t.val, hlog⟩, Subtype.ext (Complex.exp_log t.property.2)⟩

theorem quotient_puncturedExp : IsQuotientMap puncturedExp :=
  isOpenMap_puncturedExp.isQuotientMap continuous_puncturedExp surjective_puncturedExp

namespace PreparedModel.LogRoot
variable {s : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} {M : PreparedModel s Ω} (R : M.LogRoot)

theorem function_periodic : Function.Periodic R.function (R.period * (2 * (Real.pi : ℂ) * Complex.I)) := by
  intro z
  by_cases hz : z ∈ logDomain
  · exact R.periodic_value ⟨z, hz⟩
  · have hz' : z + R.period * (2 * (Real.pi : ℂ) * Complex.I) ∉ logDomain := by
      simpa [logDomain, Complex.add_re, Complex.mul_re] using hz
    have hv (w : ℂ) (hw : w ∉ logDomain) : R.function w = 0 := by
      unfold function PreparedModel.liftFunction
      exact dif_neg hw
    exact (hv _ hz').trans (hv _ hz).symm

def ramifiedFunction (t : ℂ) : ℂ := R.function (R.period * Complex.log t)

theorem scaled_log_mem (t : unitPuncture) :
    (R.period : ℂ) * Complex.log t.val ∈ logDomain := by
  change ((R.period : ℂ) * Complex.log t.val).re < 0
  have hn : (0 : ℝ) < R.period := by exact_mod_cast R.period_pos
  have hl : Real.log ‖t.val‖ < 0 := Real.log_neg (norm_pos_iff.mpr t.property.2) t.property.1
  simpa [Complex.log_re] using mul_neg_of_pos_of_neg hn hl

theorem scaled_mem (z : logDomain) : (R.period : ℂ) * z.val ∈ logDomain := by
  change ((R.period : ℂ) * z.val).re < 0
  have hn : (0 : ℝ) < R.period := by exact_mod_cast R.period_pos
  simpa using mul_neg_of_pos_of_neg hn z.property

theorem ramifiedFunction_exp (z : logDomain) :
    R.ramifiedFunction (Complex.exp z.val) = R.function (R.period * z.val) := by
  obtain ⟨n, hn⟩ := Complex.log_exp_exists z.val
  unfold ramifiedFunction
  rw [hn]
  have he : (R.period : ℂ) * (z.val + n * (2 * (Real.pi : ℂ) * Complex.I)) =
      R.period * z.val + n * (R.period * (2 * (Real.pi : ℂ) * Complex.I)) := by ring
  rw [he]
  exact (R.function_periodic.int_mul n) _

theorem ramifiedFunction_continuousOn : ContinuousOn R.ramifiedFunction unitPuncture := by
  rw [continuousOn_iff_continuous_restrict]
  apply quotient_puncturedExp.continuous_iff.mpr
  have h : Continuous (fun z : logDomain => R.function (R.period * z.val)) := by
    apply R.analytic.continuousOn.comp_continuous
      (continuous_const.mul continuous_subtype_val)
    exact R.scaled_mem
  apply h.congr
  intro z
  exact (R.ramifiedFunction_exp z).symm

end PreparedModel.LogRoot
end
end Ueda.Normalization
