module
public import UedaTypeLinearization.Normalization.FinitePrimitiveDiscs
public import Mathlib.Topology.Algebra.Polynomial

/-! The ramified base map between open discs is a genuine proper finite map. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace
open scoped Topology
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem power_disc_preimage (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 0 < n) :
    (fun t : ℂ => (a : ℂ) * t ^ n) ⁻¹' ball 0 a = ball 0 1 := by
  ext t
  simp only [mem_preimage, mem_ball_zero_iff, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  have h : a * ‖t‖ ^ n < a ↔ ‖t‖ ^ n < 1 := by constructor <;> intro h <;> nlinarith
  exact h.trans (pow_lt_one_iff_of_nonneg (norm_nonneg t) (ne_of_gt hn))

def powerDiscMap (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 0 < n) : baseDisc 1 → baseDisc a :=
  fun t => ⟨(a : ℂ) * t.val ^ n, by
    change t.val ∈ (fun z : ℂ => (a : ℂ) * z ^ n) ⁻¹' ball 0 a
    rw [power_disc_preimage a ha n hn]
    exact t.property⟩

theorem continuous_powerDiscMap (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 0 < n) :
    Continuous (powerDiscMap a ha n hn) :=
  (continuous_const.mul (continuous_subtype_val.pow n)).subtype_mk _

theorem closed_powerDiscMap (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 0 < n) :
    IsClosedMap (powerDiscMap a ha n hn) := by
  let f : ℂ → ℂ := fun t => (a : ℂ) * t ^ n
  have hf : IsClosedMap f := by
    have he : (fun t => Polynomial.eval t (Polynomial.C (a : ℂ) * Polynomial.X ^ n)) = f := by
      funext t
      simp [f]
    rw [← he]
    exact (Polynomial.C (a : ℂ) * Polynomial.X ^ n).isClosedMap_eval
  let e := Homeomorph.setCongr (power_disc_preimage a ha n hn).symm
  exact (hf.restrictPreimage (ball 0 a)).comp e.isClosedMap

theorem finite_powerDiscMap_fibre (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 0 < n)
    (x : baseDisc a) : (powerDiscMap a ha n hn ⁻¹' {x}).Finite := by
  have hfin : {t : ℂ | t ^ n = x.val / (a : ℂ)}.Finite := by
    simpa only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
      using Polynomial.finite_setOf_isRoot (Polynomial.X_pow_sub_C_ne_zero hn (x.val / (a : ℂ)))
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ha
  apply (hfin.preimage Subtype.val_injective.injOn).subset
  intro t ht
  have he : (a : ℂ) * t.val ^ n = x.val := congrArg Subtype.val (show powerDiscMap a ha n hn t = x from ht)
  change t.val ^ n = x.val / (a : ℂ)
  apply (eq_div_iff ha0).mpr
  simpa only [mul_comm] using he

theorem proper_powerDiscMap (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 0 < n) :
    IsProperMap (powerDiscMap a ha n hn) :=
  isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨continuous_powerDiscMap a ha n hn, closed_powerDiscMap a ha n hn,
      fun x => (finite_powerDiscMap_fibre a ha n hn x).isCompact⟩

end
end Ueda.Normalization
