module

public import SiegelMajorant.ChainProducts

/-!
# Admissible partitions for the small-divisor recursion

Koike, lecture notes v1.2, p. 211: finite descending lists of positive
integers of sum k, with at least two entries. The list length bound and
entry bound are consequences of these conditions. We use a finite
covering enumeration only for existence proofs, not for computation.
-/

namespace SiegelMajorant

/-- Admissible decompositions in the definition of omega_k. -/
@[expose] public def deltaAdmissible (k : ℕ) (xs : List ℕ) : Prop :=
  2 ≤ xs.length ∧ xs.sum = k ∧ (∀ n ∈ xs, 0 < n) ∧
    xs.Pairwise (fun a b : ℕ => b ≤ a)

/-- A positive list has sum at least its length. -/
public theorem delta_length_le_sum (xs : List ℕ)
    (hp : ∀ n ∈ xs, 0 < n) : xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := hp a (by simp)
    have ht := ih (fun n hn => hp n (List.mem_cons_of_mem a hn))
    simp only [List.length_cons, List.sum_cons]
    omega

/-- Each entry is at most the sum of a natural-number list. -/
public theorem delta_entry_le_sum (xs : List ℕ) (n : ℕ) (hn : n ∈ xs) :
    n ≤ xs.sum := by
  induction xs with
  | nil => simp at hn
  | cons a xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hn with h | h
    · subst n
      omega
    · have ht := ih h
      omega

/-- Every entry of an admissible partition is strictly smaller than k. -/
public theorem delta_admissible_entry_lt (k : ℕ) (xs : List ℕ)
    (hx : deltaAdmissible k xs) (n : ℕ) (hn : n ∈ xs) : n < k := by
  obtain ⟨hlen, hsum, hp, _⟩ := hx
  cases xs with
  | nil => simp at hn
  | cons a xs =>
    have ha := hp a (by simp)
    have ht : ∀ b ∈ xs, 0 < b := fun b hb => hp b (List.mem_cons_of_mem a hb)
    have hls := delta_length_le_sum xs ht
    simp only [List.length_cons] at hlen
    rw [List.sum_cons] at hsum
    rcases List.mem_cons.mp hn with h | h
    · subst n
      omega
    · have hmem := delta_entry_le_sum xs n h
      omega

/-- The explicit partition [k-1,1] proves nonemptiness for k >= 2. -/
public theorem delta_admissible_exists (k : ℕ) (hk : 2 ≤ k) :
    ∃ xs : List ℕ, deltaAdmissible k xs := by
  refine ⟨[k - 1, 1], ?_⟩
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
    omega
  · intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with h | h <;> subst n <;> omega
  · simp [List.pairwise_cons] <;> omega

/-- A finite covering list of lists, with bounded entries and length. -/
private def deltaBoundedLists (cap : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | fuel + 1 => [] :: (List.range (cap + 1)).flatMap
      (fun a => (deltaBoundedLists cap fuel).map (fun xs => a :: xs))

private theorem delta_mem_bounded (cap fuel : ℕ) (xs : List ℕ)
    (hlen : xs.length ≤ fuel) (hcap : ∀ a ∈ xs, a ≤ cap) :
    xs ∈ deltaBoundedLists cap fuel := by
  induction fuel generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [deltaBoundedLists]
    | cons a xs => simp at hlen
  | succ fuel ih =>
    cases xs with
    | nil => simp [deltaBoundedLists]
    | cons a xs =>
      have ha : a ≤ cap := hcap a (by simp)
      have ht : xs.length ≤ fuel := by
        simp only [List.length_cons] at hlen
        omega
      have htail := ih xs ht (fun b hb => hcap b (List.mem_cons_of_mem a hb))
      rw [deltaBoundedLists]
      apply List.mem_cons_of_mem []
      apply List.mem_flatMap.mpr
      refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
      exact List.mem_map.mpr ⟨xs, htail, rfl⟩

/-- An enumeration of all admissible lists. Not intended for evaluation. -/
public noncomputable def deltaPartitions (k : ℕ) : List (List ℕ) := by
  classical
  exact (deltaBoundedLists k k).filter (fun xs => decide (deltaAdmissible k xs))

public theorem delta_mem_partitions (k : ℕ) (xs : List ℕ) :
    xs ∈ deltaPartitions k ↔ deltaAdmissible k xs := by
  classical
  constructor
  · intro hx
    have hh : xs ∈ deltaBoundedLists k k ∧ deltaAdmissible k xs := by
      simpa [deltaPartitions] using hx
    exact hh.2
  · intro hx
    obtain ⟨hlen, hsum, hp, hsort⟩ := hx
    have hlen' : xs.length ≤ k := by
      rw [← hsum]
      exact delta_length_le_sum xs hp
    have hcap : ∀ n ∈ xs, n ≤ k := by
      intro n hn
      rw [← hsum]
      exact delta_entry_le_sum xs n hn
    have hm := delta_mem_bounded k k xs hlen' hcap
    have hh : xs ∈ deltaBoundedLists k k ∧ deltaAdmissible k xs :=
      ⟨hm, hlen, hsum, hp, hsort⟩
    simpa [deltaPartitions] using hh

/-- A nonempty finite list has an entry of maximum real weight. -/
private theorem delta_list_max (w : List ℕ → ℝ) (ls : List (List ℕ))
    (hne : ls ≠ []) : ∃ xs ∈ ls, ∀ ys ∈ ls, w ys ≤ w xs := by
  induction ls with
  | nil => exact (hne rfl).elim
  | cons a ls ih =>
    by_cases h : ls = []
    · subst ls
      refine ⟨a, by simp, ?_⟩
      intro ys hy
      have he : ys = a := by simpa using hy
      subst ys
      exact le_rfl
    · obtain ⟨b, hb, hmax⟩ := ih h
      rcases le_total (w a) (w b) with hab | hba
      · refine ⟨b, List.mem_cons_of_mem a hb, ?_⟩
        intro ys hy
        rcases List.mem_cons.mp hy with he | he
        · subst ys
          exact hab
        · exact hmax ys he
      · refine ⟨a, by simp, ?_⟩
        intro ys hy
        rcases List.mem_cons.mp hy with he | he
        · subst ys
          exact le_rfl
        · exact le_trans (hmax ys he) hba

/-- The maximum used to define omega_k is attained. -/
public theorem delta_partition_max (δ : ℕ → ℝ) (k : ℕ) (hk : 2 ≤ k) :
    ∃ xs : List ℕ, deltaAdmissible k xs ∧
      ∀ ys : List ℕ, deltaAdmissible k ys →
        vertexProduct δ ys ≤ vertexProduct δ xs := by
  obtain ⟨a, ha⟩ := delta_admissible_exists k hk
  have ham := (delta_mem_partitions k a).2 ha
  have hne : deltaPartitions k ≠ [] := by
    intro h
    rw [h] at ham
    simp at ham
  obtain ⟨xs, hx, hmax⟩ := delta_list_max (vertexProduct δ) (deltaPartitions k) hne
  exact ⟨xs, (delta_mem_partitions k xs).1 hx,
    fun ys hy => hmax ys ((delta_mem_partitions k ys).2 hy)⟩

end SiegelMajorant

#print axioms SiegelMajorant.delta_length_le_sum
#print axioms SiegelMajorant.delta_entry_le_sum
#print axioms SiegelMajorant.delta_admissible_entry_lt
#print axioms SiegelMajorant.delta_admissible_exists
#print axioms SiegelMajorant.delta_mem_partitions
#print axioms SiegelMajorant.delta_partition_max
