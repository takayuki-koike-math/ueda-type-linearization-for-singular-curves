module

public import SiegelMajorant.ComparisonMass
public import SiegelMajorant.LemmaII1_7
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Convergence from the normalized coefficient recurrence

The comparison series converges at 1/8 by the uniform bound on its
nonnegative partial sums. Combining its coefficient bounds with Lemma II.1.7
also gives absolute convergence for the normalized magnitude recurrence.
The connection with formal power series equations is a separate step.
-/

open scoped BigOperators

namespace SiegelMajorant

/-- The comparison series converges at the positive real point 1/8. -/
public theorem comparison_summable :
    Summable (fun n : ℕ => comparisonSequence n * (1 / 8 : ℝ) ^ n) := by
  apply summable_of_sum_range_le (c := (1 / 4 : ℝ))
  · intro n
    exact mul_nonneg (comparisonSequence_nonneg n) (pow_nonneg (by norm_num) _)
  · intro n
    exact comparisonMass_bound n

/-- A single nonnegative term is bounded by the whole partial sum. -/
public theorem comparison_coeff_weighted_bound (n : ℕ) :
    comparisonSequence n * (1 / 8 : ℝ) ^ n ≤ 1 / 4 := by
  calc
    _ ≤ comparisonMass (n + 1) := by
      rw [comparisonMass]
      have hnonneg : ∀ j ∈ Finset.range (n + 1),
          0 ≤ comparisonSequence j * (1 / 8 : ℝ) ^ j := by
        intro j _
        exact mul_nonneg (comparisonSequence_nonneg j)
          (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) j)
      exact Finset.single_le_sum hnonneg (Finset.mem_range.mpr (Nat.lt_succ_self n))
    _ ≤ _ := comparisonMass_bound _

/-- A convenient, slightly coarser exponential bound on the coefficients. -/
public theorem comparison_coeff_exp_bound (n : ℕ) :
    comparisonSequence n ≤ (8 : ℝ) ^ n := by
  have h := comparison_coeff_weighted_bound n
  have h8 : 0 ≤ (8 : ℝ) ^ n := pow_nonneg (by norm_num) _
  have heq : (1 / 8 : ℝ) * 8 = 1 := by norm_num
  calc
    comparisonSequence n =
        (comparisonSequence n * (1 / 8 : ℝ) ^ n) * 8 ^ n := by
      rw [mul_assoc, ← mul_pow, heq, one_pow, mul_one]
    _ ≤ (1 / 4 : ℝ) * 8 ^ n := mul_le_mul_of_nonneg_right h h8
    _ ≤ 8 ^ n := by linarith

/-- A coarser bound for delta, sufficient for convergence. -/
public theorem delta_exp_bound (e : ℕ → ℝ) (α : ℝ)
    (he : ∀ j : ℕ, 0 < j → 0 < e j)
    (hlower : ∀ j : ℕ, 0 < j → (2 * (j : ℝ)) ^ (-α) ≤ e j)
    (hsub : ∀ p q : ℕ, q < p → 0 < q → e (p - q) ≤ e p + e q)
    (hα : 0 < α) (n : ℕ) (hn : 0 < n) :
    deltaSequence e n ≤ majorantN2 α ^ n := by
  have hN : 1 ≤ majorantN2 α := by
    unfold majorantN2
    exact Real.one_le_rpow (by norm_num) (by linarith)
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hr : (n : ℝ) ^ (-(2 * α)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hnR (by linarith)
  calc
    deltaSequence e n ≤ (n : ℝ) ^ (-(2 * α)) * majorantN2 α ^ (n - 1) := by
      exact lemma_II_1_7 e α he hlower hsub hα n hn
    _ ≤ 1 * majorantN2 α ^ (n - 1) :=
      mul_le_mul_of_nonneg_right hr (pow_nonneg (by linarith) _)
    _ = majorantN2 α ^ (n - 1) := one_mul _
    _ ≤ majorantN2 α ^ n := pow_le_pow_right₀ hN (Nat.sub_le _ _)

/-- Exponential bound on a normalized magnitude sequence satisfying (67). -/
public theorem normalized_coeff_exp_bound (e c : ℕ → ℝ) (α : ℝ)
    (he : ∀ j : ℕ, 0 < j → 0 < e j)
    (hlower : ∀ j : ℕ, 0 < j → (2 * (j : ℝ)) ^ (-α) ≤ e j)
    (hsub : ∀ p q : ℕ, q < p → 0 < q → e (p - q) ≤ e p + e q)
    (hα : 0 < α) (hc : ∀ j : ℕ, 0 < j → 0 ≤ c j) (hc1 : c 1 = 1)
    (ha : ∀ k : ℕ, 2 ≤ k → e (k - 1) * c k ≤ coefficientSum c k)
    (n : ℕ) (hn : 0 < n) : c n ≤ (8 * majorantN2 α) ^ n := by
  calc
    c n ≤ comparisonSequence n * deltaSequence e n :=
      coefficient_majorant_constructed e c he hc hc1 ha n hn
    _ ≤ (8 : ℝ) ^ n * deltaSequence e n :=
      mul_le_mul_of_nonneg_right (comparison_coeff_exp_bound n)
        (deltaSequence_pos e he n).le
    _ ≤ (8 : ℝ) ^ n * majorantN2 α ^ n :=
      mul_le_mul_of_nonneg_left (delta_exp_bound e α he hlower hsub hα n hn)
        (pow_nonneg (by norm_num) _)
    _ = _ := (mul_pow _ _ _).symm

/-- The normalized magnitude recurrence implies convergence at an explicit
positive radius. This is not yet a theorem about formal power series. -/
public theorem normalized_coeff_summable (e c : ℕ → ℝ) (α : ℝ)
    (he : ∀ j : ℕ, 0 < j → 0 < e j)
    (hlower : ∀ j : ℕ, 0 < j → (2 * (j : ℝ)) ^ (-α) ≤ e j)
    (hsub : ∀ p q : ℕ, q < p → 0 < q → e (p - q) ≤ e p + e q)
    (hα : 0 < α) (hc0 : c 0 = 0)
    (hc : ∀ j : ℕ, 0 < j → 0 ≤ c j) (hc1 : c 1 = 1)
    (ha : ∀ k : ℕ, 2 ≤ k → e (k - 1) * c k ≤ coefficientSum c k) :
    ∃ ρ : ℝ, 0 < ρ ∧ Summable (fun n : ℕ => c n * ρ ^ n) := by
  let D : ℝ := 8 * majorantN2 α
  have hN : 0 < majorantN2 α := by
    unfold majorantN2
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hD : 0 < D := mul_pos (by norm_num) hN
  let ρ : ℝ := 1 / (2 * D)
  have hρ : 0 < ρ := div_pos (by norm_num) (mul_pos (by norm_num) hD)
  have hDρ : D * ρ = 1 / 2 := by
    dsimp [ρ]
    field_simp [ne_of_gt hD] <;> ring
  refine ⟨ρ, hρ, ?_⟩
  refine Summable.of_nonneg_of_le (f := fun n : ℕ => (1 / 2 : ℝ) ^ n) ?_ ?_
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  · intro n
    apply mul_nonneg _ (pow_nonneg hρ.le _)
    by_cases hn : n = 0
    · subst n
      rw [hc0]
    · exact hc n (by omega)
  · intro n
    by_cases hn : n = 0
    · subst n
      simp [hc0]
    · calc
        c n * ρ ^ n ≤ D ^ n * ρ ^ n :=
          mul_le_mul_of_nonneg_right
            (normalized_coeff_exp_bound e c α he hlower hsub hα hc hc1 ha n (by omega))
            (pow_nonneg hρ.le _)
        _ = (D * ρ) ^ n := (mul_pow _ _ _).symm
        _ = (1 / 2 : ℝ) ^ n := by rw [hDρ]

end SiegelMajorant

#print axioms SiegelMajorant.comparison_summable
#print axioms SiegelMajorant.comparison_coeff_weighted_bound
#print axioms SiegelMajorant.comparison_coeff_exp_bound
#print axioms SiegelMajorant.delta_exp_bound
#print axioms SiegelMajorant.normalized_coeff_exp_bound
#print axioms SiegelMajorant.normalized_coeff_summable
