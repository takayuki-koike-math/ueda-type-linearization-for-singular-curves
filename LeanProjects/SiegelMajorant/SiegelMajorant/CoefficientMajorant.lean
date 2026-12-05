module

public import SiegelMajorant.DeltaDecomposition
public import SiegelMajorant.DeltaSpineBounds
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Filter
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Ordered compositions and the coefficient majorant estimate

Koike's lecture notes v1.2, pp. 211–212, equations (66)–(68).
The finite sum counts every ordered list exactly once. The estimate is
proved for a nonnegative magnitude sequence c and a comparison sequence b
satisfying (66) and (67). The connection to formal power series and the
construction and convergence of the comparison series are separate tasks.
-/

open scoped BigOperators

namespace SiegelMajorant

/-- Positive ordered compositions of k with at least two parts. -/
@[expose] public def coefficientAdmissible (k : ℕ) (xs : List ℕ) : Prop :=
  2 ≤ xs.length ∧ xs.sum = k ∧ ∀ j ∈ xs, 0 < j

/-- A finite covering enumeration; duplicate lists will be removed below. -/
private def coefficientBoundedLists (cap : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | fuel + 1 => [] :: (List.range (cap + 1)).flatMap
      (fun a => (coefficientBoundedLists cap fuel).map (fun xs => a :: xs))

private theorem coefficient_mem_bounded (cap fuel : ℕ) (xs : List ℕ)
    (hlen : xs.length ≤ fuel) (hcap : ∀ a ∈ xs, a ≤ cap) :
    xs ∈ coefficientBoundedLists cap fuel := by
  induction fuel generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [coefficientBoundedLists]
    | cons a xs => simp at hlen
  | succ fuel ih =>
    cases xs with
    | nil => simp [coefficientBoundedLists]
    | cons a xs =>
      have ha : a ≤ cap := hcap a (by simp)
      have ht : xs.length ≤ fuel := by
        simp only [List.length_cons] at hlen
        omega
      have htail := ih xs ht (fun b hb => hcap b (List.mem_cons_of_mem a hb))
      rw [coefficientBoundedLists]
      apply List.mem_cons_of_mem []
      apply List.mem_flatMap.mpr
      refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
      exact List.mem_map.mpr ⟨xs, htail, rfl⟩

/-- The finite set contains lists, not their multisets or sorted versions. -/
public noncomputable def coefficientPartitions (k : ℕ) : Finset (List ℕ) := by
  classical
  exact (coefficientBoundedLists k k).toFinset.filter (coefficientAdmissible k)

public theorem coefficient_mem_partitions (k : ℕ) (xs : List ℕ) :
    xs ∈ coefficientPartitions k ↔ coefficientAdmissible k xs := by
  classical
  constructor
  · intro hx
    have h : xs ∈ coefficientBoundedLists k k ∧ coefficientAdmissible k xs := by
      simpa only [coefficientPartitions, Finset.mem_filter, List.mem_toFinset] using hx
    exact h.2
  · intro hx
    obtain ⟨hlen, hsum, hp⟩ := hx
    have hlen' : xs.length ≤ k := by
      rw [← hsum]
      exact delta_length_le_sum xs hp
    have hcap : ∀ j ∈ xs, j ≤ k := by
      intro j hj
      rw [← hsum]
      exact delta_entry_le_sum xs j hj
    have hm := coefficient_mem_bounded k k xs hlen' hcap
    have h : xs ∈ coefficientBoundedLists k k ∧ coefficientAdmissible k xs :=
      ⟨hm, hlen, hsum, hp⟩
    simpa only [coefficientPartitions, Finset.mem_filter, List.mem_toFinset] using h

/-- Every part used by a coefficient recursion is positive and smaller than k. -/
public theorem coefficient_part_lt (k : ℕ) (xs : List ℕ)
    (hx : xs ∈ coefficientPartitions k) (j : ℕ) (hj : j ∈ xs) :
    0 < j ∧ j < k := by
  obtain ⟨hlen, hsum, hp⟩ := (coefficient_mem_partitions k xs).1 hx
  obtain ⟨ys, hperm, hys⟩ := delta_sort_admissible k xs hlen hsum hp
  exact ⟨hp j hj, delta_admissible_entry_lt k ys hys j (hperm.mem_iff.mpr hj)⟩

/-- Sum over all ordered positive compositions with at least two parts. -/
@[expose] public noncomputable def coefficientSum (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ xs ∈ coefficientPartitions k, vertexProduct f xs

/-- Product of pointwise products. -/
public theorem coefficient_vertex_mul (f g : ℕ → ℝ) (xs : List ℕ) :
    vertexProduct (fun j => f j * g j) xs =
      vertexProduct f xs * vertexProduct g xs := by
  induction xs with
  | nil => simp [vertexProduct]
  | cons a xs ih =>
    simp only [vertexProduct, ih]
    ac_rfl

/-- Nonnegativity follows from the comparison recurrence (66). -/
public theorem comparison_coeff_nonneg (b : ℕ → ℝ) (hb1 : b 1 = 1)
    (hb : ∀ k : ℕ, 2 ≤ k → b k = coefficientSum b k)
    (k : ℕ) (hk : 0 < k) : 0 ≤ b k := by
  have H : ∀ n : ℕ, 0 < n → 0 ≤ b n := by
    intro n
    refine Nat.lt_wfRel.wf.induction
      (C := fun n : ℕ => 0 < n → 0 ≤ b n) n (fun n ih => ?_)
    intro hn
    by_cases h1 : n = 1
    · subst n
      rw [hb1]
      exact zero_le_one
    · rw [hb n (by omega), coefficientSum]
      apply Finset.sum_nonneg
      intro xs hx
      apply spine_vertex_nonneg
      intro j hj
      have h := coefficient_part_lt n xs hx j hj
      exact ih j h.2 h.1
  exact H k hk

/-- The finite-sum version of the induction step in (68). -/
public theorem coefficient_majorant_step (e c b : ℕ → ℝ)
    (he : ∀ j : ℕ, 0 < j → 0 < e j)
    (hc : ∀ j : ℕ, 0 < j → 0 ≤ c j)
    (hb : ∀ j : ℕ, 0 < j → 0 ≤ b j)
    (k : ℕ) (hk : 2 ≤ k)
    (hi : ∀ j : ℕ, 0 < j → j < k → c j ≤ b j * deltaSequence e j) :
    coefficientSum c k ≤ coefficientSum b k * (deltaSequence e k * e (k - 1)) := by
  have hE : 0 < e (k - 1) := he _ (by omega)
  simp only [coefficientSum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro xs hx
  have h := (coefficient_mem_partitions k xs).1 hx
  obtain ⟨hlen, hsum, hp⟩ := h
  have hm := spine_vertex_mono c (fun j => b j * deltaSequence e j) xs
    (fun j hj => hc j (hp j hj))
    (fun j hj => hi j (hp j hj) (coefficient_part_lt k xs hx j hj).2)
  rw [coefficient_vertex_mul] at hm
  have hd := delta_candidate_any_order e he k hk xs hlen hsum hp
  have hd' := (div_le_iff₀ hE).1 hd
  have hbp := spine_vertex_nonneg b xs (fun j hj => hb j (hp j hj))
  exact le_trans hm (mul_le_mul_of_nonneg_left hd' hbp)

/-- The coefficient form of Lemma II.1.5, with c representing |a|.
The hypotheses are exactly the comparison recurrence and magnitude inequality,
not a hypothesis of convergence or of the desired estimate. -/
public theorem coefficient_majorant_bound (e c b : ℕ → ℝ)
    (he : ∀ j : ℕ, 0 < j → 0 < e j)
    (hc : ∀ j : ℕ, 0 < j → 0 ≤ c j)
    (hc1 : c 1 = 1) (hb1 : b 1 = 1)
    (hb : ∀ k : ℕ, 2 ≤ k → b k = coefficientSum b k)
    (ha : ∀ k : ℕ, 2 ≤ k → e (k - 1) * c k ≤ coefficientSum c k)
    (k : ℕ) (hk : 0 < k) : c k ≤ b k * deltaSequence e k := by
  have H : ∀ n : ℕ, 0 < n → c n ≤ b n * deltaSequence e n := by
    intro n
    refine Nat.lt_wfRel.wf.induction
      (C := fun n : ℕ => 0 < n → c n ≤ b n * deltaSequence e n) n (fun n ih => ?_)
    intro hn
    by_cases h1 : n = 1
    · subst n
      rw [hc1, hb1, deltaSequence_one, one_mul]
    · have hn2 : 2 ≤ n := by omega
      have hE : 0 < e (n - 1) := he _ (by omega)
      have hstep := coefficient_majorant_step e c b he hc
        (fun j hj => comparison_coeff_nonneg b hb1 hb j hj) n hn2
        (fun j hj hjn => ih j hjn hj)
      rw [← hb n hn2] at hstep
      have hbound : e (n - 1) * c n ≤ e (n - 1) * (b n * deltaSequence e n) := by
        calc
          e (n - 1) * c n ≤ coefficientSum c n := ha n hn2
          _ ≤ b n * (deltaSequence e n * e (n - 1)) := hstep
          _ = e (n - 1) * (b n * deltaSequence e n) := by ac_rfl
      by_cases hgood : c n ≤ b n * deltaSequence e n
      · exact hgood
      · exact False.elim ((not_lt_of_ge hbound)
          (mul_lt_mul_of_pos_left (lt_of_not_ge hgood) hE))
  exact H k hk

end SiegelMajorant

#print axioms SiegelMajorant.coefficient_mem_partitions
#print axioms SiegelMajorant.coefficient_part_lt
#print axioms SiegelMajorant.coefficient_vertex_mul
#print axioms SiegelMajorant.comparison_coeff_nonneg
#print axioms SiegelMajorant.coefficient_majorant_step
#print axioms SiegelMajorant.coefficient_majorant_bound
