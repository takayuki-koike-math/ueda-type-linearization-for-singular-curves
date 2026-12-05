module

public import SiegelMajorant.AppendixA2Basics
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Product bounds for Appendix Lemma A.2.4

Koike's lecture notes, version 1.2, pp. 784–785.
The bounds on products are proved for lists of real numbers at least one.
For (iii), a direct induction replaces the minimizing-integer-tuple argument.
The indexed positive-integer formulation will be connected later.
-/

namespace SiegelMajorant

/-- The length and floor inequalities in A.2.4 (i). -/
public theorem lemma_A_2_4_i (k r s t : ℕ) (hs : 2 ≤ s)
    (ht : r + s = t) (hk : 2 * t - 2 ≤ k) :
    let g := k / 2
    t ≤ g + 1 ∧ g + 1 ≤ g + 1 + r ∧
      g + 1 + r ≤ g + t - 1 ∧ g + t - 1 ≤ k := by
  dsimp
  omega

/-- A sum of entries at least one is at least the length. -/
public theorem list_length_le_sum (xs : List ℝ)
    (h : ∀ a ∈ xs, 1 ≤ a) : (xs.length : ℝ) ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have hx : ∀ b ∈ xs, (1 : ℝ) ≤ b :=
      fun b hb => h b (List.mem_cons_of_mem a hb)
    have hi := ih hx
    rw [List.length_cons, Nat.cast_succ, List.sum_cons]
    linarith only [ha, hi]

/-- The elementary product lower bound used in A.2.4 (ii), (iii). -/
public theorem list_prod_ge_excess (xs : List ℝ)
    (h : ∀ a ∈ xs, 1 ≤ a) : xs.sum - (xs.length : ℝ) + 1 ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have hx : ∀ b ∈ xs, (1 : ℝ) ≤ b :=
      fun b hb => h b (List.mem_cons_of_mem a hb)
    have hi := ih hx
    have hs := list_length_le_sum xs hx
    have ha0 : 0 ≤ a := by linarith only [ha]
    have hm := mul_le_mul_of_nonneg_left hi ha0
    have hn := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hs)
    rw [List.prod_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    nlinarith only [hm, hn]

/-- The second product lower bound, valid even without the threshold on the sum.
A direct induction splits according to whether the tail's excess reaches g - 1. -/
public theorem list_prod_ge_capped_excess (g : ℝ) (hg : 1 ≤ g)
    (xs : List ℝ) (h : ∀ a ∈ xs, 1 ≤ a ∧ a ≤ g) :
    g * (xs.sum - (xs.length : ℝ) - g + 2) ≤ xs.prod := by
  induction xs with
  | nil =>
    simp only [List.sum_nil, List.length_nil, Nat.cast_zero, List.prod_nil]
    nlinarith only [sq_nonneg (g - 1)]
  | cons a xs ih =>
    have ha := h a (by simp)
    have hx : ∀ b ∈ xs, (1 : ℝ) ≤ b ∧ b ≤ g :=
      fun b hb => h b (List.mem_cons_of_mem a hb)
    have ha0 : 0 ≤ a := by linarith only [ha.1]
    have hg0 : 0 ≤ g := by linarith only [hg]
    let T : ℝ := xs.sum - (xs.length : ℝ) + 1
    have hbasic : T ≤ xs.prod := list_prod_ge_excess xs (fun b hb => (hx b hb).1)
    have hstrong : g * (T - g + 1) ≤ xs.prod := by
      have hi := ih hx
      dsimp [T]
      nlinarith only [hi]
    rw [List.prod_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have heq : g * (a + xs.sum - ((xs.length : ℝ) + 1) - g + 2) =
        g * (a + T - g) := by
      dsimp [T]
      ring
    rw [heq]
    by_cases hT : g ≤ T
    · have hn := mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr hT)
      have hn' := mul_nonneg hg0 hn
      have hm := mul_le_mul_of_nonneg_left hstrong ha0
      nlinarith only [hn', hm]
    · have hT' : T ≤ g := le_of_lt (lt_of_not_ge hT)
      have hn := mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hT')
      have hm := mul_le_mul_of_nonneg_left hbasic ha0
      nlinarith only [hn, hm]

/-- A.2.4 (ii) with k = sum xs + sum ys and η = length xs + sum ys. -/
public theorem lemma_A_2_4_ii (xs ys : List ℝ)
    (hx : ∀ a ∈ xs, 1 ≤ a) :
    (xs.sum + ys.sum) - ((xs.length : ℝ) + ys.sum) + 1 ≤ xs.prod := by
  linarith only [list_prod_ge_excess xs hx]

/-- First branch of (iii), in fact valid without the upper bound on η. -/
public theorem lemma_A_2_4_iii_low (xs ys : List ℝ)
    (hy : ∀ a ∈ ys, 1 ≤ a) :
    ((xs.length : ℝ) + ys.sum) -
      ((xs.length : ℝ) + (ys.length : ℝ)) + 1 ≤ ys.prod := by
  linarith only [list_prod_ge_excess ys hy]

/-- Second branch of (iii), in fact valid without the lower bound on η. -/
public theorem lemma_A_2_4_iii_high (g : ℝ) (hg : 1 ≤ g)
    (xs ys : List ℝ) (hy : ∀ a ∈ ys, 1 ≤ a ∧ a ≤ g) :
    (((xs.length : ℝ) + ys.sum) - g -
      ((xs.length : ℝ) + (ys.length : ℝ)) + 2) * g ≤ ys.prod := by
  have heq : (((xs.length : ℝ) + ys.sum) - g -
      ((xs.length : ℝ) + (ys.length : ℝ)) + 2) * g =
      g * (ys.sum - (ys.length : ℝ) - g + 2) := by ring
  rw [heq]
  exact list_prod_ge_capped_excess g hg ys hy

/-- A.2.4 (iv), with only the numerical inequalities needed by the proof. -/
public theorem lemma_A_2_4_iv (k g t : ℝ) (ht : 2 ≤ t)
    (hg : t - 1 ≤ g) (hk : g ≤ k - g) :
    (k - g) * (g - t + 2) ^ 2 ≤ (k - g - t + 2) * g ^ 2 := by
  have hg0 : 0 ≤ g := by linarith only [ht, hg]
  have h1 : 0 ≤ k - 2 * g := by linarith only [hk]
  have h2 : 0 ≤ 2 * g - t + 2 := by linarith only [hg, hg0]
  have h3 : 0 ≤ g - t + 2 := by linarith only [hg]
  have h4 : 0 ≤ t - 2 := by linarith only [ht]
  have hn := mul_nonneg h4 (add_nonneg (mul_nonneg h1 h2) (mul_nonneg hg0 h3))
  nlinarith only [hn]

end SiegelMajorant

#print axioms SiegelMajorant.lemma_A_2_4_i
#print axioms SiegelMajorant.list_length_le_sum
#print axioms SiegelMajorant.list_prod_ge_excess
#print axioms SiegelMajorant.list_prod_ge_capped_excess
#print axioms SiegelMajorant.lemma_A_2_4_ii
#print axioms SiegelMajorant.lemma_A_2_4_iii_low
#print axioms SiegelMajorant.lemma_A_2_4_iii_high
#print axioms SiegelMajorant.lemma_A_2_4_iv
