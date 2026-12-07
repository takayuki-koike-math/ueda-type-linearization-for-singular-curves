module
public import UedaTypeLinearization.Preparation.BoundedTaylorDivision

/-! The Taylor-tail operator annihilates actual polynomials below its order. -/
@[expose] public section
open Set Filter Metric
open scoped Topology BigOperators
namespace Ueda.Preparation
noncomputable section
open Extension BoundedHolomorphic
set_option backward.isDefEq.respectTransparency false

theorem dslope_const (c : ℂ) : dslope (fun _ : ℂ => c) 0 = 0 := by
  funext y
  by_cases hy : y = 0
  · subst y; simp
  · simp [dslope_of_ne _ hy, slope_def_field]

theorem iterate_dslope_zero (n : ℕ) : (Function.swap dslope (0 : ℂ))^[n] (0 : ℂ → ℂ) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; exact dslope_const 0

theorem iterate_dslope_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    (Function.swap dslope (0 : ℂ))^[n] (f + g) =
      (Function.swap dslope (0 : ℂ))^[n] f + (Function.swap dslope (0 : ℂ))^[n] g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    have he : dslope (f + g) 0 = dslope f 0 + dslope g 0 :=
      funext (dslope_add f g hf.differentiableAt hg.differentiableAt)
    change (Function.swap dslope (0 : ℂ))^[n] (dslope (f + g) 0) = _
    rw [he, ih (hf.dslope 0) (hg.dslope 0)]

theorem iterate_dslope_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) (n : ℕ) :
    (Function.swap dslope (0 : ℂ))^[n] (∑ i ∈ s, f i) =
      ∑ i ∈ s, (Function.swap dslope (0 : ℂ))^[n] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, iterate_dslope_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have has : AnalyticAt ℂ (∑ i ∈ s, f i) 0 :=
      Finset.analyticAt_sum s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [iterate_dslope_add (hf a (Finset.mem_insert_self a s)) has,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

theorem iterate_dslope_monomial_zero (c : ℂ) (n k : ℕ) (hk : k < n) :
    (Function.swap dslope (0 : ℂ))^[n] (fun y : ℂ => c * y ^ k) = 0 := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases k with
    | zero =>
      simp only [pow_zero, mul_one, Function.swap, dslope_const]
      exact iterate_dslope_zero n
    | succ k =>
      have he : (fun y : ℂ => c * y ^ (k + 1)) = (fun y : ℂ => y * (c * y ^ k)) := by
        funext y; ring
      rw [he]
      have hs : dslope (fun y : ℂ => y * (c * y ^ k)) 0 = (fun y => c * y ^ k) :=
        funext (dslope_mul_coordinate _ (analyticAt_const.mul (analyticAt_id.pow k)).differentiableAt)
      change (Function.swap dslope (0 : ℂ))^[n] (dslope _ 0) = _
      rw [hs]
      exact ih k (by omega)

theorem iterate_dslope_polynomial_zero (c : ℕ → ℂ) (n : ℕ) :
    (Function.swap dslope (0 : ℂ))^[n] (fun y => ∑ i ∈ Finset.range n, c i * y ^ i) = 0 := by
  have he : (fun y => ∑ i ∈ Finset.range n, c i * y ^ i) =
      ∑ i ∈ Finset.range n, (fun y : ℂ => c i * y ^ i) := by funext y; simp
  rw [he]
  rw [iterate_dslope_sum (Finset.range n) (fun i y => c i * y ^ i)
    (fun i _ => (analyticAt_const.mul (analyticAt_id.pow i) :
      AnalyticAt ℂ (fun y : ℂ => c i * y ^ i) 0)) n]
  exact Finset.sum_eq_zero (fun i hi => iterate_dslope_monomial_zero (c i) n i (Finset.mem_range.mp hi))

theorem tailOperator_eq_zero_of_polynomial (hA : Background.PlaneHolomorphicAnalytic)
    {R r : ℝ} (hr : 0 < r) (f : Hol R r) (n : ℕ) (c : ℂ → ℕ → ℂ)
    (he : ∀ z ∈ planePolydisc R r, f.function z = ∑ i ∈ Finset.range n, c z.1 i * z.2 ^ i) :
    tailOperator hA hr n f = 0 := by
  apply BoundedHolomorphic.ext
  intro z hz
  rw [function_zero hz, tailOperator_apply hA hr n f hz]
  have hc := iterate_ySlope_congr hr (fun w hw => he w hw) n hz
  rw [hc]
  change (fun y => (ySlope^[n] (fun w : ℂ × ℂ =>
    ∑ i ∈ Finset.range n, c w.1 i * w.2 ^ i)) (z.1, y)) z.2 = 0
  rw [iterate_ySlope_slice]
  change (Function.swap dslope (0 : ℂ))^[n]
    (fun y => ∑ i ∈ Finset.range n, c z.1 i * y ^ i) z.2 = 0
  rw [iterate_dslope_polynomial_zero]
  rfl

end
end Ueda.Preparation
