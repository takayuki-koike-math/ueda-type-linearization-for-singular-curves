module

public import SiegelMajorant.ChainProductBound
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Lemma II.1.6 in indexed-product notation

Koike's lecture notes, version 1.2, pp. 212–213, equation (69).
This file connects the verified list formulation with finite products over
natural-number indices. Only indices from 0 through r are relevant.
-/

open scoped BigOperators

namespace SiegelMajorant

/-- The list `[m 0, ..., m (n-1)]`, constructed by recursion on its length. -/
@[expose] public def indexedChain (m : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => m 0 :: indexedChain (fun i => m (i + 1)) n

public theorem indexedChain_length (m : ℕ → ℕ) (n : ℕ) :
    (indexedChain m n).length = n := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    change (indexedChain (fun i => m (i + 1)) n).length + 1 = n + 1
    rw [ih]

/-- Every entry of the list has an index strictly less than its length. -/
public theorem indexedChain_mem (m : ℕ → ℕ) (n a : ℕ)
    (ha : a ∈ indexedChain m n) : ∃ i : ℕ, i < n ∧ a = m i := by
  induction n generalizing m with
  | zero => simp [indexedChain] at ha
  | succ n ih =>
    change a ∈ m 0 :: indexedChain (fun i => m (i + 1)) n at ha
    rcases List.mem_cons.mp ha with h | h
    · exact ⟨0, Nat.zero_lt_succ n, h⟩
    · obtain ⟨i, hi, hval⟩ := ih (fun i => m (i + 1)) h
      exact ⟨i + 1, Nat.succ_lt_succ hi, hval⟩

/-- Adjacent strict decrease implies strict decrease for any two indices. -/
public theorem indexed_strict_decrease (m : ℕ → ℕ) (r : ℕ)
    (hstep : ∀ j : ℕ, j < r → m (j + 1) < m j) :
    ∀ j : ℕ, j ≤ r → ∀ i : ℕ, i < j → m j < m i := by
  intro j
  induction j with
  | zero =>
    intro _ i hi
    exact (Nat.not_lt_zero i hi).elim
  | succ j ih =>
    intro hj i hi
    have hstepj : m (j + 1) < m j := hstep j (lt_of_lt_of_le (Nat.lt_succ_self j) hj)
    have hij : i ≤ j := Nat.le_of_lt_succ hi
    by_cases h : i = j
    · subst i
      exact hstepj
    · exact lt_trans hstepj (ih (Nat.le_of_succ_le hj) i (lt_of_le_of_ne hij h))

/-- Pairwise strict decrease of the list follows from the indexed condition. -/
public theorem indexedChain_pairwise (m : ℕ → ℕ) (n : ℕ)
    (hdec : ∀ i j : ℕ, i < j → j < n → m j < m i) :
    (indexedChain m n).Pairwise (fun a b => b < a) := by
  induction n generalizing m with
  | zero => simp [indexedChain]
  | succ n ih =>
    change (m 0 :: indexedChain (fun i => m (i + 1)) n).Pairwise (fun a b => b < a)
    apply List.pairwise_cons.mpr
    constructor
    · intro a ha
      obtain ⟨i, hi, hval⟩ := indexedChain_mem (fun i => m (i + 1)) n a ha
      rw [hval]
      exact hdec 0 (i + 1) (Nat.zero_lt_succ i) (Nat.succ_lt_succ hi)
    · apply ih
      intro i j hij hj
      exact hdec (i + 1) (j + 1) (Nat.succ_lt_succ hij) (Nat.succ_lt_succ hj)

/-- The recursive vertex product is the usual indexed finite product. -/
public theorem indexed_vertexProduct (f : ℕ → ℝ) (m : ℕ → ℕ) (n : ℕ) :
    vertexProduct f (indexedChain m n) = ∏ j ∈ Finset.range n, f (m j) := by
  induction n generalizing m with
  | zero => simp [indexedChain, vertexProduct]
  | succ n ih =>
    change f (m 0) * vertexProduct f (indexedChain (fun i => m (i + 1)) n) =
      ∏ j ∈ Finset.range (n + 1), f (m j)
    rw [ih, Finset.prod_range_succ' (fun j => f (m j)) n]
    exact mul_comm _ _

/-- The recursive edge product is the first edge times the consecutive edges. -/
public theorem indexed_edgeProduct (w : ℕ → ℕ → ℝ) (p : ℕ)
    (m : ℕ → ℕ) (n : ℕ) :
    edgeProduct w p (indexedChain m (n + 1)) =
      w p (m 0) * ∏ j ∈ Finset.range n, w (m j) (m (j + 1)) := by
  induction n generalizing m p with
  | zero => simp [indexedChain, edgeProduct]
  | succ n ih =>
    change w p (m 0) * edgeProduct w (m 0) (indexedChain (fun i => m (i + 1)) (n + 1)) =
      w p (m 0) * ∏ j ∈ Finset.range (n + 1), w (m j) (m (j + 1))
    rw [ih, Finset.prod_range_succ' (fun j => w (m j) (m (j + 1))) n]
    ac_rfl

/-- Equation (69), with the right-hand gap product indexed from 0 rather
than 1: `j` here corresponds to `j+1` in the lecture notes.
The hypothesis `0 < α` is the original one. The unused parameters R and M
of the surrounding majorant theorem play no role in this inequality. -/
public theorem lemma_II_1_6
    (e : ℕ → ℝ) (α : ℝ)
    (he : ∀ n : ℕ, 0 < n → 0 < e n)
    (hlower : ∀ n : ℕ, 0 < n → (2 * (n : ℝ)) ^ (-α) ≤ e n)
    (hsub : ∀ p q : ℕ, q < p → 0 < q → e (p - q) ≤ e p + e q)
    (hα : 0 < α) (r : ℕ) (m : ℕ → ℕ)
    (hpos : ∀ j : ℕ, j ≤ r → 0 < m j)
    (hstep : ∀ j : ℕ, j < r → m (j + 1) < m j) :
    (∏ j ∈ Finset.range (r + 1), 1 / e (m j)) ≤
      ((2 : ℝ) ^ (2 * α + 1)) ^ (r + 1) * (m 0 : ℝ) ^ α *
        (∏ j ∈ Finset.range r, ((m j : ℝ) - (m (j + 1) : ℝ)) ^ α) := by
  have hp : ∀ a ∈ indexedChain m (r + 1), 0 < a := by
    intro a ha
    obtain ⟨i, hi, hval⟩ := indexedChain_mem m (r + 1) a ha
    rw [hval]
    exact hpos i (Nat.le_of_lt_succ hi)
  have hd : (indexedChain m (r + 1)).Pairwise (fun a b => b < a) := by
    apply indexedChain_pairwise
    intro i j hij hj
    exact indexed_strict_decrease m r hstep j (Nat.le_of_lt_succ hj) i hij
  have hv : chainReciprocalProduct e (indexedChain m (r + 1)) =
      ∏ j ∈ Finset.range (r + 1), 1 / e (m j) :=
    indexed_vertexProduct (fun i => 1 / e i) m (r + 1)
  have hg : chainGapProduct α (indexedChain m (r + 1)) =
      (m 0 : ℝ) ^ α * ∏ j ∈ Finset.range r, ((m j : ℝ) - (m (j + 1) : ℝ)) ^ α := by
    change edgeProduct (gapWeight α) 0 (indexedChain m (r + 1)) = _
    rw [indexed_edgeProduct, gapWeight_anchor]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    exact gapWeight_desc α (m j) (m (j + 1)) (hstep j (Finset.mem_range.mp hj)).le
  have h := chain_product_bound e α he hlower hsub hα.le (indexedChain m (r + 1)) hp hd
  rw [hv, hg, indexedChain_length] at h
  simpa only [mul_assoc] using h

end SiegelMajorant

#print axioms SiegelMajorant.indexedChain_length
#print axioms SiegelMajorant.indexedChain_mem
#print axioms SiegelMajorant.indexed_strict_decrease
#print axioms SiegelMajorant.indexedChain_pairwise
#print axioms SiegelMajorant.indexed_vertexProduct
#print axioms SiegelMajorant.indexed_edgeProduct
#print axioms SiegelMajorant.lemma_II_1_6
