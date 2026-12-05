
module

public import Mathlib.Basic.Real.Basic

namespace SiegelMajorant

/-- Equation (70), p. 213 of Koike's lecture notes, version 1.2.
The conclusion is written using division rather than inverse notation. -/
public theorem eq70
    (e : ℕ → ℝ)
    (he : ∀ n : ℕ, 0 < n → 0 < e n)
    (hsub : ∀ p q : ℕ, q < p → 0 < q →
      e (p - q) ≤ e p + e q)
    (p q : ℕ) (hpq : q < p) (hq : 0 < q) :
    min (1 / e p) (1 / e q) ≤ 2 / e (p - q) := by
  have hp : 0 < p := lt_trans hq hpq
  have hd : 0 < e (p - q) := he _ (Nat.sub_pos_of_lt hpq)
  have hsum : e (p - q) ≤ e p + e q := hsub p q hpq hq
  rcases le_total (e p) (e q) with h | h
  · refine le_trans (min_le_right _ _) ?_
    apply (div_le_div_iff₀ (he q hq) hd).2
    rw [one_mul, two_mul]
    exact le_trans hsum (add_le_add_left h (e q))
  · refine le_trans (min_le_left _ _) ?_
    apply (div_le_div_iff₀ (he p hp) hd).2
    rw [one_mul, two_mul]
    exact le_trans hsum (add_le_add_right h (e p))

end SiegelMajorant

#print axioms SiegelMajorant.eq70
