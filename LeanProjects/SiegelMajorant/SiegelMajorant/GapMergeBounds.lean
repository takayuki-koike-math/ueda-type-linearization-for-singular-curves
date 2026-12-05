module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bounds for merging two gaps

Local inequalities used in the interior deletion step in the proof of
Lemma II.1.6, p. 213 of Koike's lecture notes, version 1.2.
The exponent is real, and no integrality assumption on the gaps is needed here.
-/

namespace SiegelMajorant

/-- The elementary inequality used when two neighboring gaps are merged. -/
public theorem gap_merge_base (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) * min a b ≤ 2 * a * b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    have hab : a + b ≤ 2 * b := by
      rw [two_mul]
      exact add_le_add_left h b
    calc
      (a + b) * a ≤ (2 * b) * a := mul_le_mul_of_nonneg_right hab ha
      _ = 2 * a * b := by ac_rfl
  · rw [min_eq_right h]
    have hab : a + b ≤ 2 * a := by
      rw [two_mul]
      exact add_le_add_right h a
    exact mul_le_mul_of_nonneg_right hab hb

/-- The same estimate after raising both sides to a nonnegative real power. -/
public theorem gap_merge_rpow (a b α : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 0 ≤ α) :
    (a + b) ^ α * (min a b) ^ α ≤ (2 : ℝ) ^ α * a ^ α * b ^ α := by
  have hm : 0 ≤ min a b := le_min ha hb
  have hs : 0 ≤ a + b := add_nonneg ha hb
  calc
    (a + b) ^ α * (min a b) ^ α = ((a + b) * min a b) ^ α :=
      (Real.mul_rpow hs hm).symm
    _ ≤ (2 * a * b) ^ α :=
      Real.rpow_le_rpow (mul_nonneg hs hm) (gap_merge_base a b ha hb) hα
    _ = (2 : ℝ) ^ α * a ^ α * b ^ α := by
      rw [Real.mul_rpow (mul_nonneg zero_le_two ha) hb,
        Real.mul_rpow zero_le_two ha]

/-- Local cost of deleting an interior term. The two hypotheses on `z`
are supplied by the neighboring-pair bounds when `z` is the least reciprocal. -/
public theorem gap_removal_bound (a b α z : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hα : 0 ≤ α)
    (hza : z ≤ 2 * (2 * a) ^ α) (hzb : z ≤ 2 * (2 * b) ^ α) :
    z * (a + b) ^ α ≤ (2 : ℝ) ^ (2 * α + 1) * a ^ α * b ^ α := by
  have hm : 0 ≤ min a b := le_min ha.le hb.le
  have hz : z ≤ 2 * (2 * min a b) ^ α := by
    rcases le_total a b with h | h
    · simpa only [min_eq_left h] using hza
    · simpa only [min_eq_right h] using hzb
  have hc : (2 : ℝ) ^ (2 * α + 1) = 2 * (2 : ℝ) ^ α * (2 : ℝ) ^ α := by
    rw [two_mul, Real.rpow_add zero_lt_two (α + α) 1,
      Real.rpow_add zero_lt_two α α, Real.rpow_one]
    ac_rfl
  have hk : 0 ≤ 2 * (2 : ℝ) ^ α :=
    mul_nonneg zero_le_two (Real.rpow_nonneg zero_le_two α)
  calc
    z * (a + b) ^ α ≤ (2 * (2 * min a b) ^ α) * (a + b) ^ α :=
      mul_le_mul_of_nonneg_right hz (Real.rpow_nonneg (add_nonneg ha.le hb.le) α)
    _ = (2 * (2 : ℝ) ^ α) * ((a + b) ^ α * (min a b) ^ α) := by
      rw [Real.mul_rpow zero_le_two hm]
      ac_rfl
    _ ≤ (2 * (2 : ℝ) ^ α) * ((2 : ℝ) ^ α * a ^ α * b ^ α) :=
      mul_le_mul_of_nonneg_left (gap_merge_rpow a b α ha.le hb.le hα) hk
    _ = (2 : ℝ) ^ (2 * α + 1) * a ^ α * b ^ α := by
      rw [hc]
      ac_rfl

end SiegelMajorant

#print axioms SiegelMajorant.gap_merge_base
#print axioms SiegelMajorant.gap_merge_rpow
#print axioms SiegelMajorant.gap_removal_bound
