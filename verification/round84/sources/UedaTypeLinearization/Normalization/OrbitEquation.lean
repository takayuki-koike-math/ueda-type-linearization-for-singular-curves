module
public import UedaTypeLinearization.Normalization.RootProducts

/-! The descended orbit polynomial cuts out exactly one branch away from the
center. Its coefficients are actual convergent holomorphic functions. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace Topology
open scoped Topology BigOperators
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem periodic_int_shift_reduction {F : ℂ → ℂ} {c : ℂ} {n : ℕ} (hn : 0 < n)
    (hp : Function.Periodic F (n*c)) (z : ℂ) (k : ℤ) :
    ∃ j : ℕ, j < n ∧ F (z + k*c) = F (z + j*c) := by
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
  let j := (k % (n : ℤ)).toNat
  have hj : (j : ℤ) = k % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hnZ))
  have hjn : j < n := by exact_mod_cast (hj ▸ Int.emod_lt_of_pos k hnZ)
  refine ⟨j, hjn, ?_⟩
  have hk : k = j + (n : ℤ) * (k / n) := by rw [hj]; exact (Int.emod_add_mul_ediv k n).symm
  have he : z + (k : ℂ)*c = (z + (j : ℂ)*c) + (k / n : ℤ) * ((n : ℂ)*c) := by
    have hcast := congrArg (fun a : ℤ => (a : ℂ)) hk
    push_cast at hcast
    rw [hcast]
    ring
  rw [he]
  exact (hp.int_mul (k / n)) _

namespace PreparedModel.LogRoot
variable {s : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} {M : PreparedModel s Ω} (R : M.LogRoot)

theorem orbitPolynomial_natDegree (z : ℂ) : (R.orbitPolynomial z).natDegree = R.period := by
  unfold orbitPolynomial rootProduct
  rw [natDegree_prod _ _ (fun _ _ => X_sub_C_ne_zero _)]
  simp

theorem orbitPolynomial_eval_iff (u : logDomain) (e : RootSpace M.family)
    (hp : rootProjection M.family e = logarithmicParameter M.radius M.radius_pos u) :
    (R.orbitPolynomial u.val).eval e.val.2 = 0 ↔ e ∈ Set.range R.rootMap := by
  have ha0 : (M.radius : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt M.radius_pos
  have hpoint : e.val.1.val = (M.radius : ℂ) * Complex.exp u.val := congrArg Subtype.val hp
  have hne : e ≠ M.origin := by
    intro he
    have hzero : e.val.1.val = 0 := by rw [he]; rfl
    exact logarithmicParameter_ne_zero M.radius M.radius_pos u (hpoint.symm.trans hzero)
  have heval : (R.orbitPolynomial u.val).eval e.val.2 =
      ∏ k ∈ Finset.range R.period, (e.val.2 - R.orbitRoot k u.val) := by
    simp [orbitPolynomial, rootProduct, Polynomial.eval_prod]
  rw [heval, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨k, hk, he⟩
    let v := logShift (k * expPeriod) (by simp [expPeriod]) u
    have hvp : logarithmicParameter M.radius M.radius_pos v =
        logarithmicParameter M.radius M.radius_pos u := by
      simpa only [v, expPeriod, Int.cast_natCast] using
        logarithmicParameter_int_shift M.radius M.radius_pos (k : ℤ) u
    have hL : R.lift v = e := by
      apply Subtype.ext
      apply Prod.ext
      · exact (congrFun R.projection v).trans (hvp.trans hp.symm)
      · have hf := M.liftFunction_apply R.lift v
        exact hf.symm.trans (sub_eq_zero.mp he).symm
    rw [← hL]
    exact R.lift_mem_range_rootMap v
  · intro he
    rw [R.range_rootMap] at he
    obtain ⟨v, hv⟩ := (mem_insert_iff.mp he).resolve_left hne
    have hexp : Complex.exp v.val = Complex.exp u.val := by
      apply mul_left_cancel₀ ha0
      rw [← R.projection_value v, hv]
      exact hpoint
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    obtain ⟨j, hj, heq⟩ := periodic_int_shift_reduction R.period_pos R.function_periodic u.val k
    refine ⟨j, Finset.mem_range.mpr hj, sub_eq_zero.mpr ?_⟩
    have hf := M.liftFunction_apply R.lift v
    change R.function v.val = (R.lift v).val.2 at hf
    rw [hv] at hf
    calc
      e.val.2 = R.function v.val := hf.symm
      _ = R.function (u.val + k * expPeriod) := congrArg R.function hk
      _ = R.orbitRoot j u.val := heq

def branchPolynomial (t : ℂ) : ℂ[X] :=
  ∑ i ∈ Finset.range (R.period + 1), C (R.orbitCoefficient i t) * X ^ i

theorem branchPolynomial_eq (t : ℂ) (ht : t ≠ 0) :
    R.branchPolynomial t = R.orbitPolynomial (Complex.log t) := by
  rw [(R.orbitPolynomial (Complex.log t)).as_sum_range_C_mul_X_pow, R.orbitPolynomial_natDegree]
  apply Finset.sum_congr rfl
  intro i hi
  rw [R.orbitCoefficient_eq i t ht]

def branchEquation (z : ℂ × ℂ) : ℂ := (R.branchPolynomial (z.1 / M.radius)).eval z.2

theorem branchEquation_analytic :
    AnalyticOnNhd ℂ R.branchEquation {z : ℂ × ℂ | z.1 ∈ ball 0 M.radius} := by
  intro z hz
  have ha0 : (M.radius : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt M.radius_pos
  have hnorm : z.1 / (M.radius : ℂ) ∈ ball 0 1 := by
    apply mem_ball_zero_iff.mpr
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos M.radius_pos,
      div_lt_one M.radius_pos]
    exact mem_ball_zero_iff.mp hz
  have hfun : R.branchEquation = fun w : ℂ × ℂ =>
      ∑ i ∈ Finset.range (R.period+1), R.orbitCoefficient i (w.1/M.radius) * w.2^i := by
    funext w
    simp [branchEquation, branchPolynomial, Polynomial.eval_finsetSum]
  rw [hfun]
  have hs := Finset.analyticAt_sum (Finset.range (R.period+1)) (fun i _ =>
    ((R.orbitCoefficient_analytic i _ hnorm).comp
      (f := fun w : ℂ × ℂ => w.1 / M.radius) analyticAt_fst.div_const).mul (analyticAt_snd.pow i))
  convert hs using 1
  ext w
  simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Function.comp_apply]

theorem branchEquation_root_iff (e : RootSpace M.family) (h0 : e.val.1.val ≠ 0) :
    R.branchEquation (rootPoint e) = 0 ↔ e ∈ Set.range R.rootMap := by
  have ha0 : (M.radius : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt M.radius_pos
  have hn : ‖e.val.1.val / (M.radius : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos M.radius_pos,
      div_lt_one M.radius_pos]
    exact mem_ball_zero_iff.mp e.val.1.property
  let t : unitPuncture := ⟨e.val.1.val / M.radius, hn, div_ne_zero h0 ha0⟩
  let u : logDomain := ⟨Complex.log t.val, log_mem_halfplane t⟩
  have hp : rootProjection M.family e = logarithmicParameter M.radius M.radius_pos u := by
    apply Subtype.ext
    change e.val.1.val = (M.radius : ℂ) * Complex.exp (Complex.log (e.val.1.val / M.radius))
    rw [Complex.exp_log t.property.2]
    change e.val.1.val = (M.radius : ℂ) * (e.val.1.val / (M.radius : ℂ))
    field_simp
  change (R.branchPolynomial t.val).eval e.val.2 = 0 ↔ _
  rw [R.branchPolynomial_eq t.val t.property.2]
  exact R.orbitPolynomial_eval_iff u e hp

end PreparedModel.LogRoot
end
end Ueda.Normalization
