module
public import UedaTypeLinearization.Normalization.RootLiftFunctions
public import UedaTypeLinearization.Normalization.CoveringPeriodicity
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Complex.CoveringMap

/-! The simply-connected logarithmic parameter domain for a punctured disc. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace
open scoped Topology
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false

def logDomain : Opens ℂ := ⟨{z | z.re < 0}, isOpen_lt Complex.continuous_re continuous_const⟩

def logBasepoint : logDomain := ⟨-1, by norm_num [logDomain]⟩

instance : ContractibleSpace logDomain := by
  apply ((convex_Iio (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap).contractibleSpace
  exact ⟨-1, by norm_num⟩

instance : LocallyPathConnectedSpace logDomain := logDomain.isOpen.locallyPathConnectedSpace

def logarithmicParameter (a : ℝ) (ha : 0 < a) : C(logDomain, baseDisc a) where
  toFun z := ⟨(a : ℂ) * Complex.exp z.val, by
    apply mem_ball_zero_iff.mpr
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, Complex.norm_exp]
    have h : Real.exp z.val.re < 1 := by simpa using Real.exp_lt_exp.mpr z.property
    nlinarith⟩
  continuous_toFun := (continuous_const.mul (Complex.continuous_exp.comp continuous_subtype_val)).subtype_mk _

theorem logarithmicParameter_ne_zero (a : ℝ) (ha : 0 < a) (z : logDomain) :
    (logarithmicParameter a ha z).val ≠ 0 :=
  mul_ne_zero (by exact_mod_cast (ne_of_gt ha)) (Complex.exp_ne_zero z.val)

def logShift (c : ℂ) (hc : c.re = 0) : logDomain ≃ₜ logDomain where
  toFun z := ⟨z.val + c, by
    change (z.val + c).re < 0
    rw [Complex.add_re, hc, add_zero]
    exact z.property⟩
  invFun z := ⟨z.val - c, by
    change (z.val - c).re < 0
    rw [Complex.sub_re, hc, sub_zero]
    exact z.property⟩
  left_inv z := Subtype.ext (add_sub_cancel_right z.val c)
  right_inv z := Subtype.ext (sub_add_cancel z.val c)
  continuous_toFun := (continuous_subtype_val.add continuous_const).subtype_mk _
  continuous_invFun := (continuous_subtype_val.sub continuous_const).subtype_mk _

def logDeckShift : logDomain ≃ₜ logDomain := logShift (2 * (Real.pi : ℂ) * Complex.I) (by simp)

theorem logarithmicParameter_shift (a : ℝ) (ha : 0 < a) (z : logDomain) :
    logarithmicParameter a ha (logDeckShift z) = logarithmicParameter a ha z := by
  apply Subtype.ext
  change (a : ℂ) * Complex.exp (z.val + 2 * (Real.pi : ℂ) * Complex.I) = _
  rw [Complex.exp_periodic]
  rfl

theorem logShift_iterate (c : ℂ) (hc : c.re = 0) (n : ℕ) (z : logDomain) :
    ((logShift c hc)^[n] z).val = z.val + n * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ((logShift c hc)^[n] z).val + c = _
    rw [ih, Nat.cast_add, Nat.cast_one]
    ring

end
end Ueda.Normalization
