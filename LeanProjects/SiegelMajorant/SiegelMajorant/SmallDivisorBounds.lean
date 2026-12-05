module

public import SiegelMajorant.Eq70
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Preliminary small-divisor bounds

Preparatory estimates for Lemma II.1.6 in Koike's lecture notes,
version 1.2, pp. 212–213. The bounds use the real exponent directly.
-/

namespace SiegelMajorant

/-- The lower bound on `e n` implies an upper bound on its reciprocal. -/
public theorem reciprocal_bound
    (e : ℕ → ℝ) (α : ℝ)
    (he : ∀ n : ℕ, 0 < n → 0 < e n)
    (hlower : ∀ n : ℕ, 0 < n → (2 * (n : ℝ)) ^ (-α) ≤ e n)
    (n : ℕ) (hn : 0 < n) :
    1 / e n ≤ (2 * (n : ℝ)) ^ α := by
  have hx : 0 < 2 * (n : ℝ) := mul_pos zero_lt_two (Nat.cast_pos.mpr hn)
  have hpow : 0 < (2 * (n : ℝ)) ^ α := Real.rpow_pos_of_pos hx α
  have h := hlower n hn
  rw [Real.rpow_neg hx.le, ← one_div] at h
  apply (div_le_iff₀ (he n hn)).2
  rw [mul_comm]
  exact (div_le_iff₀ hpow).1 h

/-- Combining equation (70) with the reciprocal estimate bounds the smaller
of two reciprocals by a power of the gap. -/
public theorem neighbor_min_bound
    (e : ℕ → ℝ) (α : ℝ)
    (he : ∀ n : ℕ, 0 < n → 0 < e n)
    (hlower : ∀ n : ℕ, 0 < n → (2 * (n : ℝ)) ^ (-α) ≤ e n)
    (hsub : ∀ p q : ℕ, q < p → 0 < q → e (p - q) ≤ e p + e q)
    (p q : ℕ) (hpq : q < p) (hq : 0 < q) :
    min (1 / e p) (1 / e q) ≤ 2 * (2 * ((p - q : ℕ) : ℝ)) ^ α := by
  calc
    min (1 / e p) (1 / e q) ≤ 2 / e (p - q) := eq70 e he hsub p q hpq hq
    _ = 2 * (1 / e (p - q)) := by simp only [div_eq_mul_inv, one_mul]
    _ ≤ 2 * (2 * ((p - q : ℕ) : ℝ)) ^ α :=
      mul_le_mul_of_nonneg_left
        (reciprocal_bound e α he hlower (p - q) (Nat.sub_pos_of_lt hpq)) zero_le_two

end SiegelMajorant

#print axioms SiegelMajorant.reciprocal_bound
#print axioms SiegelMajorant.neighbor_min_bound
