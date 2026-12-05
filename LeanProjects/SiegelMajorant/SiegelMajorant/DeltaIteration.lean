module

public import SiegelMajorant.DeltaDecomposition

/-!
# Iteration along the largest part

Koike's lecture notes v1.2, pp. 214–217, especially (77)–(78).
The original index K is fixed. A chain starts at n ≤ K with K < 2*n.
Its nonterminal blocks are stored separately from the final block, which
includes the absorbed last head. The construction uses strong induction
on n, not a numerical enumeration of decomposition trees.
-/

namespace SiegelMajorant

/-- Consecutive differences along a chain starting at n. -/
@[expose] public def spineGapsFrom (n : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: ns => (n - a) :: spineGapsFrom a ns

/-- The last index of a chain with specified initial index. -/
@[expose] public def spineEnd (n : ℕ) : List ℕ → ℕ
  | [] => n
  | a :: ns => spineEnd a ns

/-- Product of the weights of all nonterminal blocks. -/
@[expose] public noncomputable def blockProduct (f : ℕ → ℝ) : List (List ℕ) → ℝ
  | [] => 1
  | bs :: rest => vertexProduct f bs * blockProduct f rest

/-- One consecutive gap for each entry after the initial index. -/
public theorem spineGapsFrom_length (n : ℕ) (ns : List ℕ) :
    (spineGapsFrom n ns).length = ns.length := by
  induction ns generalizing n with
  | nil => rfl
  | cons a ns ih => simp only [spineGapsFrom, List.length_cons, ih]

/-- The differences of a strictly decreasing chain are positive. -/
public theorem spineGapsFrom_pos (n : ℕ) (ns : List ℕ)
    (h : (n :: ns).Pairwise (fun a b : ℕ => b < a)) :
    ∀ j ∈ spineGapsFrom n ns, 0 < j := by
  induction ns generalizing n with
  | nil => simp [spineGapsFrom]
  | cons a ns ih =>
    have hh := List.pairwise_cons.mp h
    have ha : a < n := hh.1 a (by simp)
    intro j hj
    simp only [spineGapsFrom, List.mem_cons] at hj
    rcases hj with hj | hj
    · subst j
      omega
    · exact ih a hh.2 j hj

/-- Certificate for (78), including the chain and all block-sum constraints.
The chain is `n :: tail`. `blocks` contains only the nonterminal blocks;
`finalBlock` contains the last maximizing partition in its entirety. -/
public structure DeltaSpine (e : ℕ → ℝ) (K n : ℕ) where
  tail : List ℕ
  blocks : List (List ℕ)
  finalBlock : List ℕ
  chain_order : (n :: tail).Pairwise (fun a b : ℕ => b < a)
  chain_range : ∀ j ∈ n :: tail, K < 2 * j ∧ j ≤ n
  block_small : ∀ bs ∈ blocks, bs ≠ [] ∧ ∀ j ∈ bs, 0 < j ∧ 2 * j ≤ K
  block_sums : blocks.map List.sum = spineGapsFrom n tail
  final_length : 2 ≤ finalBlock.length
  final_small : ∀ j ∈ finalBlock, 0 < j ∧ 2 * j ≤ K
  final_sum : finalBlock.sum = spineEnd n tail
  final_large : K < 2 * finalBlock.sum
  total_sum : (spineGapsFrom n tail).sum + finalBlock.sum = n
  factorization : deltaSequence e n =
    vertexProduct (fun j : ℕ => 1 / e (j - 1)) (n :: tail) *
      blockProduct (deltaSequence e) blocks * vertexProduct (deltaSequence e) finalBlock

/-- Iteration terminates: each recursive call is at a strictly smaller index.
We actually prove the statement for every large current index n ≤ K. -/
public theorem delta_iteration (e : ℕ → ℝ) (K : ℕ) (hK : 2 ≤ K)
    (n : ℕ) (hn : n ≤ K) (hlarge : K < 2 * n) :
    Nonempty (DeltaSpine e K n) := by
  revert hn hlarge
  refine Nat.lt_wfRel.wf.induction
    (C := fun n : ℕ => n ≤ K → K < 2 * n → Nonempty (DeltaSpine e K n)) n
    (fun n ih => ?_)
  intro hn hlarge
  have hn2 : 2 ≤ n := by omega
  obtain ⟨a, bs, ha, hlt, hne, hsum, hb, hval⟩ := delta_max_head e n hn2
  have hsmall : ∀ j ∈ bs, 0 < j ∧ 2 * j ≤ K := by
    intro j hj
    have hh := hb j hj
    exact ⟨hh.1, le_trans hh.2.2 hn⟩
  by_cases hstop : 2 * a ≤ K
  · -- The largest child is already small: absorb it into the final block.
    have hlen : 2 ≤ (a :: bs).length := by
      cases bs with
      | nil => exact (hne rfl).elim
      | cons b rest => simp only [List.length_cons]; omega
    refine ⟨{
      tail := []
      blocks := []
      finalBlock := a :: bs
      chain_order := by simp
      chain_range := ?_
      block_small := by simp
      block_sums := rfl
      final_length := hlen
      final_small := ?_
      final_sum := ?_
      final_large := ?_
      total_sum := ?_
      factorization := ?_ }⟩
    · intro j hj
      have hj' : j = n := by simpa using hj
      subst j
      exact ⟨hlarge, le_rfl⟩
    · intro j hj
      rcases List.mem_cons.mp hj with hj | hj
      · subst j
        exact ⟨ha, hstop⟩
      · exact hsmall j hj
    · simpa only [List.sum_cons, spineEnd] using hsum
    · rw [List.sum_cons, hsum]
      exact hlarge
    · simp only [spineGapsFrom, List.sum_nil, zero_add, List.sum_cons]
      exact hsum
    · simp only [vertexProduct, blockProduct, mul_one]
      rw [hval]
      ac_rfl
  · -- Otherwise recurse at the largest child a and prepend the current block.
    have hnext : K < 2 * a := by omega
    have haK : a ≤ K := by omega
    obtain ⟨d⟩ := ih a hlt haK hnext
    have hgap : bs.sum = n - a := by omega
    refine ⟨{
      tail := a :: d.tail
      blocks := bs :: d.blocks
      finalBlock := d.finalBlock
      chain_order := ?_
      chain_range := ?_
      block_small := ?_
      block_sums := ?_
      final_length := d.final_length
      final_small := d.final_small
      final_sum := ?_
      final_large := d.final_large
      total_sum := ?_
      factorization := ?_ }⟩
    · apply List.pairwise_cons.mpr
      refine ⟨?_, d.chain_order⟩
      intro j hj
      exact lt_of_le_of_lt (d.chain_range j hj).2 hlt
    · intro j hj
      rcases List.mem_cons.mp hj with hj | hj
      · subst j
        exact ⟨hlarge, le_rfl⟩
      · have hh := d.chain_range j hj
        exact ⟨hh.1, le_trans hh.2 hlt.le⟩
    · intro cs hc
      rcases List.mem_cons.mp hc with hc | hc
      · subst cs
        exact ⟨hne, hsmall⟩
      · exact d.block_small cs hc
    · simp only [List.map_cons, spineGapsFrom, d.block_sums, hgap]
    · simpa only [spineEnd] using d.final_sum
    · simp only [spineGapsFrom, List.sum_cons]
      have ht := d.total_sum
      omega
    · calc
        deltaSequence e n =
            (1 / e (n - 1)) * vertexProduct (deltaSequence e) bs * deltaSequence e a := hval
        _ = _ := by
          rw [d.factorization]
          simp only [vertexProduct, blockProduct]
          ac_rfl

/-- The original iteration starts at n = K. -/
public theorem delta_iteration_root (e : ℕ → ℝ) (k : ℕ) (hk : 2 ≤ k) :
    Nonempty (DeltaSpine e k k) :=
  delta_iteration e k hk k le_rfl (by omega)

end SiegelMajorant

#print axioms SiegelMajorant.spineGapsFrom_length
#print axioms SiegelMajorant.spineGapsFrom_pos
#print axioms SiegelMajorant.delta_iteration
#print axioms SiegelMajorant.delta_iteration_root
