module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Elementary inequalities for Siegel's combinatorial lemma

Koike's lecture notes, version 1.2, Appendix §A.2.1, pp. 782–783.
The statements of Lemmas A.2.1–A.2.3 are preserved. Instead of the
calculus proofs in the notes, we use induction and algebraic inequalities.
-/

namespace SiegelMajorant

private theorem a2_1_shifted (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

/-- Lemma A.2.1. Both sides are natural numbers. -/
public theorem lemma_A_2_1 (t : ℕ) (ht : 2 ≤ t) :
    t - 1 ≤ 2 ^ (t - 2) := by
  have h := a2_1_shifted (t - 2)
  have he : t - 1 = (t - 2) + 1 := by omega
  rw [he]
  exact h

private theorem a2_2_shifted (n : ℕ) :
    (2 * n + 5) ^ 2 ≤ 2 ^ (3 * n + 5) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change (2 * (n + 1) + 5) ^ 2 ≤ 2 ^ (3 * (n + 1) + 5)
    rw [show 3 * (n + 1) + 5 = (3 * n + 5) + 3 by omega, Nat.pow_add]
    change (2 * (n + 1) + 5) ^ 2 ≤ 2 ^ (3 * n + 5) * 8
    calc
      (2 * (n + 1) + 5) ^ 2 ≤ (2 * n + 5) ^ 2 * 8 := by
        nlinarith only [Nat.zero_le n, Nat.zero_le (n ^ 2)]
      _ ≤ 2 ^ (3 * n + 5) * 8 := Nat.mul_le_mul_right 8 ih

/-- Lemma A.2.2. Both sides are natural numbers. -/
public theorem lemma_A_2_2 (t : ℕ) (ht : 3 ≤ t) :
    (2 * t - 1) ^ 2 ≤ 2 ^ (3 * t - 4) := by
  have h := a2_2_shifted (t - 3)
  have h₁ : 2 * t - 1 = 2 * (t - 3) + 5 := by omega
  have h₂ : 3 * t - 4 = 3 * (t - 3) + 5 := by omega
  rw [h₁, h₂]
  exact h

/-- On a nonnegative interval the cubic `(c-u)*u^2` has its minimum
at one of the endpoints. The proof splits at the threshold `3*v = 2*c`. -/
public theorem cubic_endpoint_min (c u v w : ℝ)
    (hu : 0 ≤ u) (huv : u ≤ v) (hvw : v ≤ w) :
    min ((c - u) * u ^ 2) ((c - w) * w ^ 2) ≤ (c - v) * v ^ 2 := by
  have hv : 0 ≤ v := le_trans hu huv
  have hw : 0 ≤ w := le_trans hv hvw
  by_cases h : 3 * v ≤ 2 * c
  · have hA := mul_nonneg (sub_nonneg.mpr h) (add_nonneg hv hu)
    have hB := mul_nonneg (sub_nonneg.mpr huv)
      (add_nonneg hv (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hu))
    have hD : 0 ≤ c * (v + u) - (v ^ 2 + v * u + u ^ 2) := by
      nlinarith only [hA, hB]
    have hC := mul_nonneg (sub_nonneg.mpr huv) hD
    apply le_trans (min_le_left _ _)
    nlinarith only [hC]
  · have h' : 2 * c ≤ 3 * v := le_of_lt (lt_of_not_ge h)
    have hA := mul_nonneg (sub_nonneg.mpr h') (add_nonneg hw hv)
    have hB := mul_nonneg (sub_nonneg.mpr hvw)
      (add_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hw) hv)
    have hD : 0 ≤ w ^ 2 + w * v + v ^ 2 - c * (w + v) := by
      nlinarith only [hA, hB]
    have hC := mul_nonneg (sub_nonneg.mpr hvw) hD
    apply le_trans (min_le_right _ _)
    nlinarith only [hC]

/-- Lemma A.2.3 in pointwise form: every value on the subinterval is at
least the smaller endpoint value. The smaller endpoint is in the interval,
so this also gives attainment of the minimum at an endpoint. -/
public theorem lemma_A_2_3 (a b a₀ b₀ x : ℝ)
    (ha : a ≤ a₀) (hax : a₀ ≤ x) (hxb : x ≤ b₀) (hb : b₀ ≤ b) :
    min ((b + 1 - a₀) * (a₀ - (a - 1)) ^ 2)
        ((b + 1 - b₀) * (b₀ - (a - 1)) ^ 2) ≤
      (b + 1 - x) * (x - (a - 1)) ^ 2 := by
  have hu : 0 ≤ a₀ - (a - 1) := by linarith
  have huv : a₀ - (a - 1) ≤ x - (a - 1) := by linarith
  have hvw : x - (a - 1) ≤ b₀ - (a - 1) := by linarith
  have h := cubic_endpoint_min (b - a + 2) (a₀ - (a - 1))
    (x - (a - 1)) (b₀ - (a - 1)) hu huv hvw
  have h₁ : b - a + 2 - (a₀ - (a - 1)) = b + 1 - a₀ := by ring
  have h₂ : b - a + 2 - (b₀ - (a - 1)) = b + 1 - b₀ := by ring
  have h₃ : b - a + 2 - (x - (a - 1)) = b + 1 - x := by ring
  simpa only [h₁, h₂, h₃] using h

end SiegelMajorant

#print axioms SiegelMajorant.lemma_A_2_1
#print axioms SiegelMajorant.lemma_A_2_2
#print axioms SiegelMajorant.cubic_endpoint_min
#print axioms SiegelMajorant.lemma_A_2_3
