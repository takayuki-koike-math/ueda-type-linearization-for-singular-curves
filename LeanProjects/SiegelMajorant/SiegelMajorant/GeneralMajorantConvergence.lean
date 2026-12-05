module

public import SiegelMajorant.MajorantConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# General positive constants in the coefficient recurrence

Remark II.1.3 and equation (60) of Koike's lecture notes v1.2.
We normalize the magnitude recurrence with K = max 1 (max R M).
This is still a statement about coefficient sequences, not yet the
coefficient comparison for a formal power series equation.
-/

open scoped BigOperators

namespace SiegelMajorant

/-- The weighted composition sum for general R and M. -/
@[expose] public noncomputable def weightedCoefficientSum
    (R M : ℝ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ xs ∈ coefficientPartitions k, R * M ^ (xs.length - 2) * vertexProduct c xs

/-- Coefficients of K A(u/K), applied to magnitudes. -/
@[expose] public noncomputable def scaledMagnitude
    (K : ℝ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  (K * c n) * (1 / K) ^ n

/-- The scaling factor for a product over a composition. -/
public theorem scaledMagnitude_product (K : ℝ) (c : ℕ → ℝ) (xs : List ℕ) :
    vertexProduct (scaledMagnitude K c) xs =
      K ^ xs.length * vertexProduct c xs * (1 / K) ^ xs.sum := by
  induction xs with
  | nil => simp [vertexProduct]
  | cons a xs ih =>
    simp only [vertexProduct, ih, List.length_cons, List.sum_cons, pow_succ, pow_add,
      scaledMagnitude]
    ring

/-- The weight K R M^(r-2) is no greater than K^r. -/
public theorem general_weight_bound (R M K : ℝ)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hRK : R ≤ K) (hMK : M ≤ K)
    (r : ℕ) (hr : 2 ≤ r) : K * (R * M ^ (r - 2)) ≤ K ^ r := by
  have hK : 0 ≤ K := le_trans hR hRK
  have hp : M ^ (r - 2) ≤ K ^ (r - 2) := pow_le_pow_left₀ hM hMK _
  calc
    _ ≤ K * (K * K ^ (r - 2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hRK hp (pow_nonneg hM _) hK) hK
    _ = K ^ r := by
      have h : r = 2 + (r - 2) := by omega
      calc
        K * (K * K ^ (r - 2)) = K ^ 2 * K ^ (r - 2) := by ring
        _ = K ^ (2 + (r - 2)) := (pow_add K _ _).symm
        _ = K ^ r := by rw [← h]

/-- Scaling transforms the weighted magnitude inequality into (67). -/
public theorem scaledMagnitude_recurrence (e c : ℕ → ℝ) (R M K : ℝ)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hK : 0 < K)
    (hRK : R ≤ K) (hMK : M ≤ K)
    (hc : ∀ j : ℕ, 0 < j → 0 ≤ c j)
    (ha : ∀ k : ℕ, 2 ≤ k → e (k - 1) * c k ≤ weightedCoefficientSum R M c k)
    (k : ℕ) (hk : 2 ≤ k) :
    e (k - 1) * scaledMagnitude K c k ≤ coefficientSum (scaledMagnitude K c) k := by
  have hq : 0 ≤ (1 / K : ℝ) := div_nonneg zero_le_one hK.le
  calc
    _ = (K * (e (k - 1) * c k)) * (1 / K) ^ k := by
      simp only [scaledMagnitude]
      ring
    _ ≤ (K * weightedCoefficientSum R M c k) * (1 / K) ^ k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha k hk) hK.le)
        (pow_nonneg hq _)
    _ ≤ _ := by
      simp only [weightedCoefficientSum, coefficientSum, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro xs hx
      obtain ⟨hlen, hsum, hp⟩ := (coefficient_mem_partitions k xs).1 hx
      have hprod : 0 ≤ vertexProduct c xs :=
        spine_vertex_nonneg c xs (fun j hj => hc j (hp j hj))
      rw [scaledMagnitude_product, hsum]
      calc
        _ = (K * (R * M ^ (xs.length - 2)) * vertexProduct c xs) * (1 / K) ^ k := by ring
        _ ≤ (K ^ xs.length * vertexProduct c xs) * (1 / K) ^ k :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (general_weight_bound R M K hR hM hRK hMK _ hlen)
              hprod) (pow_nonneg hq _)

/-- Undo the coefficient scaling without using negative integer exponents. -/
public theorem scaledMagnitude_cancel (K : ℝ) (hK : 0 < K) (c : ℕ → ℝ) (n : ℕ) :
    scaledMagnitude K c n * K ^ n = K * c n := by
  have hq : (1 / K : ℝ) * K = 1 := by field_simp [ne_of_gt hK] <;> ring
  rw [scaledMagnitude, mul_assoc, ← mul_pow, hq, one_pow, mul_one]

/-- General weighted magnitude recurrence implies a geometric coefficient bound. -/
public theorem general_coeff_exp_bound (e c : ℕ → ℝ) (α R M : ℝ)
    (he : ∀ j : ℕ, 0 < j → 0 < e j)
    (hlower : ∀ j : ℕ, 0 < j → (2 * (j : ℝ)) ^ (-α) ≤ e j)
    (hsub : ∀ p q : ℕ, q < p → 0 < q → e (p - q) ≤ e p + e q)
    (hα : 0 < α) (hR : 0 < R) (hM : 0 < M)
    (hc : ∀ j : ℕ, 0 < j → 0 ≤ c j) (hc1 : c 1 = 1)
    (ha : ∀ k : ℕ, 2 ≤ k → e (k - 1) * c k ≤ weightedCoefficientSum R M c k)
    (n : ℕ) (hn : 0 < n) :
    c n ≤ (8 * majorantN2 α * max 1 (max R M)) ^ n := by
  let K : ℝ := max 1 (max R M)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hRK : R ≤ K := le_trans (le_max_left R M) (le_max_right 1 (max R M))
  have hMK : M ≤ K := le_trans (le_max_right R M) (le_max_right 1 (max R M))
  have hq : 0 ≤ (1 / K : ℝ) := div_nonneg zero_le_one hK.le
  have hd : ∀ j : ℕ, 0 < j → 0 ≤ scaledMagnitude K c j := by
    intro j hj
    rw [scaledMagnitude]
    exact mul_nonneg (mul_nonneg hK.le (hc j hj)) (pow_nonneg hq _)
  have hd1 : scaledMagnitude K c 1 = 1 := by
    rw [scaledMagnitude, hc1, mul_one, pow_one]
    field_simp [ne_of_gt hK] <;> ring
  have hrec := scaledMagnitude_recurrence e c R M K hR.le hM.le hK hRK hMK hc ha
  have hb := normalized_coeff_exp_bound e (scaledMagnitude K c) α he hlower hsub hα hd hd1 hrec n hn
  calc
    c n = 1 * c n := (one_mul _).symm
    _ ≤ K * c n := mul_le_mul_of_nonneg_right hK1 (hc n hn)
    _ = scaledMagnitude K c n * K ^ n := (scaledMagnitude_cancel K hK c n).symm
    _ ≤ (8 * majorantN2 α) ^ n * K ^ n :=
      mul_le_mul_of_nonneg_right hb (pow_nonneg hK.le _)
    _ = _ := (mul_pow _ _ _).symm

/-- Absolute convergence in the general positive-constant magnitude recurrence.
The connection to equation (59) in the formal power series ring is separate. -/
public theorem general_coeff_summable (e c : ℕ → ℝ) (α R M : ℝ)
    (he : ∀ j : ℕ, 0 < j → 0 < e j)
    (hlower : ∀ j : ℕ, 0 < j → (2 * (j : ℝ)) ^ (-α) ≤ e j)
    (hsub : ∀ p q : ℕ, q < p → 0 < q → e (p - q) ≤ e p + e q)
    (hα : 0 < α) (hR : 0 < R) (hM : 0 < M)
    (hc0 : c 0 = 0) (hc : ∀ j : ℕ, 0 < j → 0 ≤ c j) (hc1 : c 1 = 1)
    (ha : ∀ k : ℕ, 2 ≤ k → e (k - 1) * c k ≤ weightedCoefficientSum R M c k) :
    ∃ ρ : ℝ, 0 < ρ ∧ Summable (fun n : ℕ => c n * ρ ^ n) := by
  let D : ℝ := 8 * majorantN2 α * max 1 (max R M)
  have hN : 0 < majorantN2 α := by
    unfold majorantN2
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hK : 0 < max (1 : ℝ) (max R M) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hD : 0 < D := mul_pos (mul_pos (by norm_num) hN) hK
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
            (general_coeff_exp_bound e c α R M he hlower hsub hα hR hM hc hc1 ha n (by omega))
            (pow_nonneg hρ.le _)
        _ = (D * ρ) ^ n := (mul_pow _ _ _).symm
        _ = (1 / 2 : ℝ) ^ n := by rw [hDρ]

end SiegelMajorant

#print axioms SiegelMajorant.scaledMagnitude_product
#print axioms SiegelMajorant.general_weight_bound
#print axioms SiegelMajorant.scaledMagnitude_recurrence
#print axioms SiegelMajorant.scaledMagnitude_cancel
#print axioms SiegelMajorant.general_coeff_exp_bound
#print axioms SiegelMajorant.general_coeff_summable
