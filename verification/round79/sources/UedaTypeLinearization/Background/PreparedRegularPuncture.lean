module
public import UedaTypeLinearization.LocalExtension.WeierstrassPreparationInput
public import UedaTypeLinearization.LocalExtension.ResultantTransversality

/-! A reduced prepared equation has nonzero vertical derivative at every
nearby zero other than the origin. No singular-locus input is used. -/
@[expose] public section
open Set Filter Metric Polynomial
open scoped Topology
namespace Ueda.Extension
noncomputable section

theorem coefficientPolynomial_central_eval (c : ℂ → ℕ → ℂ) (k : ℕ)
    (htop : c 0 k = 1) (hlow : ∀ i < k, c 0 i = 0) (y : ℂ) :
    (coefficientPolynomial c (k + 1) 0).eval y = y ^ k := by
  rw [coefficientPolynomial_eval_sum, Finset.sum_range_succ]
  have hz : ∑ i ∈ Finset.range k, c 0 i * y ^ i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hlow i (Finset.mem_range.mp hi), zero_mul]
  rw [hz, htop, one_mul, zero_add]

theorem PlanePreparation.exists_punctured_vertical_regularity
    {s : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} (Q : PlanePreparation s Ω)
    (hSimple : Background.ReducedWeierstrassSimpleFibres)
    (hred : NoRepeatedAnalyticFactorAt s 0) :
    ∃ r : ℝ, 0 < r ∧ r < Q.baseRadius ∧
      ∀ z ∈ planePolydisc r Q.fiberRadius,
        s (Q.coordinateChange z) = 0 → z ≠ 0 →
        deriv (fun t => s (Q.coordinateChange (z.1, t))) z.2 ≠ 0 := by
  obtain ⟨r, hr, hrR, _, _, _, hv⟩ := exists_prepared_radius_with_vertical_regularity
    Q.coefficient Q.degree Q.degree_pos Q.baseRadius Q.fiberRadius 1
    Q.baseRadius_pos (by norm_num) Q.coefficient_analytic Q.leading_one Q.lower_zero
    (Q.resultant_not_zero_germ hSimple hred)
    (fun z => s (Q.coordinateChange z)) Q.unit Q.unit_analytic Q.unit_nonzero Q.factorization
  refine ⟨r, hr, hrR, ?_⟩
  intro z hz hs0 hz0
  have hx0 : z.1 ≠ 0 := by
    intro hx
    have hzR : z ∈ planePolydisc Q.baseRadius Q.fiberRadius :=
      ⟨ball_subset_ball hrR.le hz.1, hz.2⟩
    have hP := (mul_eq_zero.mp ((Q.factorization z hzR).symm.trans hs0)).resolve_left
      (Q.unit_nonzero z hzR)
    rw [hx, coefficientPolynomial_central_eval Q.coefficient Q.degree
      (Q.leading_one 0 (mem_ball_self Q.baseRadius_pos)) Q.lower_zero] at hP
    apply hz0
    exact Prod.ext hx (eq_zero_of_pow_eq_zero hP)
  exact hv z.1 (ball_subset_closedBall hz.1) hx0 z.2 hz.2 hs0

end
end Ueda.Extension
