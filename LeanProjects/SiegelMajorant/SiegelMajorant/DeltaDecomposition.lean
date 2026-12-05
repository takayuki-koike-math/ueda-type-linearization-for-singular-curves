module

public import SiegelMajorant.DeltaRecursion
public import Init.Data.List.Sort.Lemmas

/-!
# Order-independent partition bounds and one decomposition step

Koike's lecture notes, v1.2, p. 214, equations (74)–(75).
Permuting a partition does not change its weight. Separating the largest
entry of a maximizing partition yields a nonempty block of smaller entries.
The repeated decomposition and its termination are treated separately.
-/

namespace SiegelMajorant

/-- A finite product is invariant under a permutation, including multiplicities. -/
public theorem vertexProduct_perm (f : ℕ → ℝ) {xs ys : List ℕ}
    (h : xs.Perm ys) : vertexProduct f xs = vertexProduct f ys := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [vertexProduct, ih]
  | swap a b zs =>
    simp only [vertexProduct]
    ac_rfl
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

/-- An unordered positive partition has an admissible descending rearrangement. -/
public theorem delta_sort_admissible (k : ℕ) (xs : List ℕ)
    (hlen : 2 ≤ xs.length) (hsum : xs.sum = k)
    (hp : ∀ j ∈ xs, 0 < j) :
    ∃ ys : List ℕ, ys.Perm xs ∧ deltaAdmissible k ys := by
  let cmp : ℕ → ℕ → Bool := fun a b => decide (b ≤ a)
  let ys := xs.mergeSort cmp
  have hperm : ys.Perm xs := List.mergeSort_perm xs cmp
  have htrans : ∀ a b c : ℕ, cmp a b = true → cmp b c = true → cmp a c = true := by
    intro a b c hab hbc
    have h₁ : b ≤ a := by simpa [cmp] using hab
    have h₂ : c ≤ b := by simpa [cmp] using hbc
    simpa [cmp] using (le_trans h₂ h₁ : c ≤ a)
  have htotal : ∀ a b : ℕ, (cmp a b || cmp b a) = true := by
    intro a b
    rcases le_total b a with hab | hba
    · simp [cmp, hab]
    · simp [cmp, hba]
  have hsorted : ys.Pairwise (fun a b : ℕ => cmp a b = true) := by
    exact List.pairwise_mergeSort (le := cmp) htrans htotal xs
  refine ⟨ys, hperm, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hperm.length_eq]
    exact hlen
  · rw [hperm.sum_nat]
    exact hsum
  · intro j hj
    exact hp j (hperm.mem_iff.mp hj)
  · simpa only [cmp, decide_eq_true_eq] using hsorted

/-- The recursive maximum bounds every positive partition, in any order. -/
public theorem delta_candidate_any_order (e : ℕ → ℝ)
    (he : ∀ j : ℕ, 0 < j → 0 < e j) (k : ℕ) (hk : 2 ≤ k)
    (xs : List ℕ) (hlen : 2 ≤ xs.length) (hsum : xs.sum = k)
    (hp : ∀ j ∈ xs, 0 < j) :
    vertexProduct (deltaSequence e) xs / e (k - 1) ≤ deltaSequence e k := by
  obtain ⟨ys, hperm, hys⟩ := delta_sort_admissible k xs hlen hsum hp
  have hprod := vertexProduct_perm (deltaSequence e) hperm
  rw [← hprod]
  exact deltaSequence_candidate_le e he k hk ys hys

/-- One maximizing decomposition: the head is positive and strictly smaller
than k, the tail is nonempty and all its entries are at most half of k.
The tail has sum k minus the head. This is the algebraic step in (75). -/
public theorem delta_max_head (e : ℕ → ℝ) (k : ℕ) (hk : 2 ≤ k) :
    ∃ a : ℕ, ∃ xs : List ℕ,
      0 < a ∧ a < k ∧ xs ≠ [] ∧ a + xs.sum = k ∧
      (∀ b ∈ xs, 0 < b ∧ b ≤ a ∧ 2 * b ≤ k) ∧
      deltaSequence e k =
        (1 / e (k - 1)) * vertexProduct (deltaSequence e) xs * deltaSequence e a := by
  obtain ⟨ys, hys, hval, _⟩ := deltaSequence_max e k hk
  cases ys with
  | nil =>
    have hlen := hys.1
    simp at hlen
  | cons a xs =>
    have hlt : a < k := delta_admissible_entry_lt k (a :: xs) hys a (by simp)
    obtain ⟨hlen, hsum, hp, hsort⟩ := hys
    have ha : 0 < a := hp a (by simp)
    have hne : xs ≠ [] := by
      intro h
      subst xs
      simp at hlen
    have hs : a + xs.sum = k := by simpa only [List.sum_cons] using hsum
    have hhead := (List.pairwise_cons.mp hsort).1
    refine ⟨a, xs, ha, hlt, hne, hs, ?_, ?_⟩
    · intro b hb
      have hbp : 0 < b := hp b (List.mem_cons_of_mem a hb)
      have hba : b ≤ a := hhead b hb
      have hbs := delta_entry_le_sum xs b hb
      exact ⟨hbp, hba, by omega⟩
    · calc
        deltaSequence e k =
            (deltaSequence e a * vertexProduct (deltaSequence e) xs) / e (k - 1) := by
          simpa only [vertexProduct] using hval
        _ = (1 / e (k - 1)) * vertexProduct (deltaSequence e) xs * deltaSequence e a := by
          simp only [div_eq_mul_inv, one_mul]
          ac_rfl

end SiegelMajorant

#print axioms SiegelMajorant.vertexProduct_perm
#print axioms SiegelMajorant.delta_sort_admissible
#print axioms SiegelMajorant.delta_candidate_any_order
#print axioms SiegelMajorant.delta_max_head
