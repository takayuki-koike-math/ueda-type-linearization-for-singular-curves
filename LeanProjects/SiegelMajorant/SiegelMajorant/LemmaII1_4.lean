module

public import SiegelMajorant.AppendixA2ListBridge
public import SiegelMajorant.LemmaII1_6
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Lemma II.1.4 (Siegel's combinatorial inequality)

Koike's lecture notes, version 1.2, p. 210, equation (62).
Indices start at zero. The two half-sum conditions are stated over the reals,
and the necessary integer floor bounds are derived in the proof.
The final bound uses division by 8^(r+s-1) instead of a negative exponent.
-/

open scoped BigOperators

namespace SiegelMajorant

/-- Cast the entries of the previously defined indexed natural-number list. -/
@[expose] public noncomputable def a2RealList (f : ℕ → ℕ) (n : ℕ) : List ℝ :=
  List.map (fun a : ℕ => (a : ℝ)) (indexedChain f n)

public theorem a2RealList_length (f : ℕ → ℕ) (n : ℕ) :
    (a2RealList f n).length = n := by
  simp [a2RealList, indexedChain_length]

public theorem a2RealList_mem (f : ℕ → ℕ) (n : ℕ) (a : ℝ)
    (ha : a ∈ a2RealList f n) : ∃ i : ℕ, i < n ∧ a = (f i : ℝ) := by
  have hm : a ∈ List.map (fun b : ℕ => (b : ℝ)) (indexedChain f n) := by
    simpa only [a2RealList] using ha
  obtain ⟨b, hb, hba⟩ := List.mem_map.mp hm
  obtain ⟨i, hi, hbi⟩ := indexedChain_mem f n b hb
  exact ⟨i, hi, by rw [← hba, hbi]⟩

public theorem a2RealList_sum (f : ℕ → ℕ) (n : ℕ) :
    (a2RealList f n).sum = ∑ j ∈ Finset.range n, (f j : ℝ) := by
  induction n generalizing f with
  | zero => simp [a2RealList, indexedChain]
  | succ n ih =>
    change (f 0 : ℝ) + (a2RealList (fun i => f (i + 1)) n).sum = _
    rw [ih, Finset.sum_range_succ' (fun j => (f j : ℝ)) n]
    exact add_comm _ _

public theorem a2RealList_prod (f : ℕ → ℕ) (n : ℕ) :
    (a2RealList f n).prod = ∏ j ∈ Finset.range n, (f j : ℝ) := by
  induction n generalizing f with
  | zero => simp [a2RealList, indexedChain]
  | succ n ih =>
    change (f 0 : ℝ) * (a2RealList (fun i => f (i + 1)) n).prod = _
    rw [ih, Finset.prod_range_succ' (fun j => (f j : ℝ)) n]
    exact mul_comm _ _

/-- Explicit compatibility of natural-number and real-valued finite sums. -/
public theorem a2_cast_indexed_sum (f : ℕ → ℕ) (n : ℕ) :
    ((∑ j ∈ Finset.range n, f j : ℕ) : ℝ) =
      ∑ j ∈ Finset.range n, (f j : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, ih, Finset.sum_range_succ]

/-- A positive integer bounded by k/2 is bounded by floor(k/2). -/
public theorem a2_floor_upper (k a : ℕ) (h : (a : ℝ) ≤ (k : ℝ) / 2) :
    a ≤ k / 2 := by
  have hr : (2 : ℝ) * (a : ℝ) ≤ (k : ℝ) := by linarith only [h]
  have hn : 2 * a ≤ k := by exact_mod_cast hr
  omega

/-- An integer strictly above k/2 is at least floor(k/2)+1. -/
public theorem a2_floor_lower (k a : ℕ) (h : (k : ℝ) / 2 < (a : ℝ)) :
    k / 2 + 1 ≤ a := by
  have hr : (k : ℝ) < 2 * (a : ℝ) := by linarith only [h]
  have hn : k < 2 * a := by exact_mod_cast hr
  omega

/-- Equation (62), with the positive power of 8 moved to the left-hand side
of the product comparison. The original one-based indices are shifted to 0. -/
public theorem lemma_II_1_4_scaled
    (r s k : ℕ) (x y : ℕ → ℕ) (hs : 2 ≤ s)
    (hx : ∀ j : ℕ, j < r → 0 < x j)
    (hy : ∀ j : ℕ, j < s → 0 < y j)
    (hk : k = (∑ j ∈ Finset.range r, x j) + (∑ j ∈ Finset.range s, y j))
    (hhalf : (k : ℝ) / 2 < ∑ j ∈ Finset.range s, (y j : ℝ))
    (hcap : ∀ j : ℕ, j < s → (y j : ℝ) ≤ (k : ℝ) / 2) :
    (k : ℝ) ^ 3 ≤ (8 : ℝ) ^ (r + s - 1) *
      ((∏ j ∈ Finset.range r, (x j : ℝ)) *
        (∏ j ∈ Finset.range s, (y j : ℝ) ^ 2)) := by
  let xs := a2RealList x r
  let ys := a2RealList y s
  have hxl : xs.length = r := a2RealList_length x r
  have hyl : ys.length = s := a2RealList_length y s
  have hsl : 2 ≤ ys.length := by rw [hyl]; exact hs
  have hxp : ∀ a ∈ xs, (1 : ℝ) ≤ a := by
    intro a ha
    obtain ⟨i, hi, hval⟩ := a2RealList_mem x r a ha
    rw [hval]
    have hp : 1 ≤ x i := hx i hi
    exact_mod_cast hp
  have hyp : ∀ a ∈ ys, (1 : ℝ) ≤ a ∧ a ≤ ((k / 2 : ℕ) : ℝ) := by
    intro a ha
    obtain ⟨i, hi, hval⟩ := a2RealList_mem y s a ha
    rw [hval]
    constructor
    · have hp : 1 ≤ y i := hy i hi
      exact_mod_cast hp
    · have hb := a2_floor_upper k (y i) (hcap i hi)
      exact_mod_cast hb
  have hxs : xs.sum = ∑ j ∈ Finset.range r, (x j : ℝ) := a2RealList_sum x r
  have hys : ys.sum = ∑ j ∈ Finset.range s, (y j : ℝ) := a2RealList_sum y s
  have hsum : (k : ℝ) = xs.sum + ys.sum := by
    rw [hxs, hys, ← a2_cast_indexed_sum x r, ← a2_cast_indexed_sum y s, ← Nat.cast_add]
    exact congrArg (fun n : ℕ => (n : ℝ)) hk
  have hf : ((k / 2 : ℕ) : ℝ) + 1 ≤ ys.sum := by
    have hh : (k : ℝ) / 2 < ((∑ j ∈ Finset.range s, y j : ℕ) : ℝ) := by
      rw [a2_cast_indexed_sum]
      exact hhalf
    have hn := a2_floor_lower k (∑ j ∈ Finset.range s, y j) hh
    have hr : ((k / 2 + 1 : ℕ) : ℝ) ≤ ((∑ j ∈ Finset.range s, y j : ℕ) : ℝ) := by
      exact_mod_cast hn
    rw [Nat.cast_add, Nat.cast_one, a2_cast_indexed_sum] at hr
    rw [hys]
    exact hr
  have h := a2_list_scaled k xs ys hsl hxp hyp hsum hf
  have hpX : xs.prod = ∏ j ∈ Finset.range r, (x j : ℝ) := a2RealList_prod x r
  have hpY : ys.prod = ∏ j ∈ Finset.range s, (y j : ℝ) := a2RealList_prod y s
  rw [hxl, hyl, hpX, hpY] at h
  have hsq : (∏ j ∈ Finset.range s, (y j : ℝ)) ^ 2 =
      ∏ j ∈ Finset.range s, (y j : ℝ) ^ 2 := by
    simp only [pow_two, Finset.prod_mul_distrib]
  rw [hsq] at h
  exact h

/-- Lemma II.1.4 in the original indexed-product form, with the factor
8^(1-t) written equivalently as 1 / 8^(t-1), where t = r+s. -/
public theorem lemma_II_1_4
    (r s k : ℕ) (x y : ℕ → ℕ) (hs : 2 ≤ s)
    (hx : ∀ j : ℕ, j < r → 0 < x j)
    (hy : ∀ j : ℕ, j < s → 0 < y j)
    (hk : k = (∑ j ∈ Finset.range r, x j) + (∑ j ∈ Finset.range s, y j))
    (hhalf : (k : ℝ) / 2 < ∑ j ∈ Finset.range s, (y j : ℝ))
    (hcap : ∀ j : ℕ, j < s → (y j : ℝ) ≤ (k : ℝ) / 2) :
    (k : ℝ) ^ 3 / (8 : ℝ) ^ (r + s - 1) ≤
      (∏ j ∈ Finset.range r, (x j : ℝ)) *
        (∏ j ∈ Finset.range s, (y j : ℝ) ^ 2) := by
  have hp : 0 < (8 : ℝ) ^ (r + s - 1) := pow_pos (by norm_num) _
  apply (div_le_iff₀ hp).2
  rw [mul_comm]
  exact lemma_II_1_4_scaled r s k x y hs hx hy hk hhalf hcap

end SiegelMajorant

#print axioms SiegelMajorant.a2RealList_length
#print axioms SiegelMajorant.a2RealList_mem
#print axioms SiegelMajorant.a2RealList_sum
#print axioms SiegelMajorant.a2RealList_prod
#print axioms SiegelMajorant.a2_cast_indexed_sum
#print axioms SiegelMajorant.a2_floor_upper
#print axioms SiegelMajorant.a2_floor_lower
#print axioms SiegelMajorant.lemma_II_1_4_scaled
#print axioms SiegelMajorant.lemma_II_1_4
