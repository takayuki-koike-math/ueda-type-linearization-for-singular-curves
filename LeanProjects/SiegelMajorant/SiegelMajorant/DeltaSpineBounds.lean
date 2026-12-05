module

public import SiegelMajorant.DeltaIteration
public import SiegelMajorant.LambdaBounds
public import SiegelMajorant.ChainProductBound

/-!
# Estimates along the decomposition spine

Koike's lecture notes v1.2, p. 217, equations (79) and (80).
The induction hypothesis is used only at positive indices smaller than k.
For (80) we use the already verified list form of Lemma II.1.6 and shift
all spine indices by one. The real exponent and constants are unchanged.
-/

namespace SiegelMajorant

/-- A product of pointwise nonnegative weights is nonnegative. -/
public theorem spine_vertex_nonneg (f : ℕ → ℝ) (xs : List ℕ)
    (h : ∀ j ∈ xs, 0 ≤ f j) : 0 ≤ vertexProduct f xs := by
  induction xs with
  | nil => simp [vertexProduct]
  | cons a xs ih =>
    simp only [vertexProduct]
    exact mul_nonneg (h a (by simp)) (ih (fun j hj => h j (List.mem_cons_of_mem a hj)))

/-- Comparison of the weights of the same list. -/
public theorem spine_vertex_mono (f g : ℕ → ℝ) (xs : List ℕ)
    (hf : ∀ j ∈ xs, 0 ≤ f j) (hfg : ∀ j ∈ xs, f j ≤ g j) :
    vertexProduct f xs ≤ vertexProduct g xs := by
  induction xs with
  | nil => simp [vertexProduct]
  | cons a xs ih =>
    simp only [vertexProduct]
    exact mul_le_mul (hfg a (by simp))
      (ih (fun j hj => hf j (List.mem_cons_of_mem a hj))
        (fun j hj => hfg j (List.mem_cons_of_mem a hj)))
      (spine_vertex_nonneg f xs (fun j hj => hf j (List.mem_cons_of_mem a hj)))
      (le_trans (hf a (by simp)) (hfg a (by simp)))

/-- The nonterminal block product has nonnegative weights. -/
public theorem spine_block_nonneg (f : ℕ → ℝ) (blocks : List (List ℕ))
    (hf : ∀ j : ℕ, 0 ≤ f j) : 0 ≤ blockProduct f blocks := by
  induction blocks with
  | nil => simp [blockProduct]
  | cons bs blocks ih =>
    simp only [blockProduct]
    exact mul_nonneg (spine_vertex_nonneg f bs (fun j _ => hf j)) ih

/-- Apply (73) separately to all nonterminal blocks. -/
public theorem spine_blocks_lambda_bound (e : ℕ → ℝ) (α : ℝ) (hα : 0 ≤ α)
    (he : ∀ j : ℕ, 0 < j → 0 < e j) (k : ℕ) (hk : 2 ≤ k)
    (hδ : ∀ j : ℕ, 0 < j → j < k → deltaSequence e j ≤ lambdaMajorant α j)
    (blocks : List (List ℕ))
    (hsmall : ∀ bs ∈ blocks, bs ≠ [] ∧ ∀ j ∈ bs, 0 < j ∧ 2 * j ≤ k) :
    blockProduct (deltaSequence e) blocks ≤
      vertexProduct (lambdaMajorant α) (blocks.map List.sum) := by
  induction blocks with
  | nil => simp [blockProduct, vertexProduct]
  | cons bs blocks ih =>
    have hb := hsmall bs (by simp)
    have hp : ∀ j ∈ bs, 0 < j := fun j hj => (hb.2 j hj).1
    have hs : 0 < bs.sum := by
      have hl := delta_length_le_sum bs hp
      cases bs with
      | nil => exact (hb.1 rfl).elim
      | cons a xs => simp only [List.length_cons] at hl; omega
    have hbound := lambda_block_bound α hα (deltaSequence e) bs hb.1 hp
      (fun j hj => ⟨(deltaSequence_pos e he j).le,
        hδ j (hp j hj) (by have hh := (hb.2 j hj).2; omega)⟩)
    have hi := ih (fun cs hc => hsmall cs (List.mem_cons_of_mem bs hc))
    simp only [blockProduct, List.map_cons, vertexProduct]
    exact mul_le_mul hbound hi
      (spine_block_nonneg (deltaSequence e) blocks (fun j => (deltaSequence_pos e he j).le))
      (lambda_pos α bs.sum hs).le

/-- Equation (79): keep every entry of the terminal block separate. -/
public theorem spine_lambda_bound (e : ℕ → ℝ) (α : ℝ) (hα : 0 ≤ α)
    (he : ∀ j : ℕ, 0 < j → 0 < e j) (k : ℕ) (hk : 2 ≤ k)
    (hδ : ∀ j : ℕ, 0 < j → j < k → deltaSequence e j ≤ lambdaMajorant α j)
    (d : DeltaSpine e k k) :
    blockProduct (deltaSequence e) d.blocks * vertexProduct (deltaSequence e) d.finalBlock ≤
      vertexProduct (lambdaMajorant α) (spineGapsFrom k d.tail) *
        vertexProduct (lambdaMajorant α) d.finalBlock := by
  have hb := spine_blocks_lambda_bound e α hα he k hk hδ d.blocks d.block_small
  rw [d.block_sums] at hb
  have hf := spine_vertex_mono (deltaSequence e) (lambdaMajorant α) d.finalBlock
    (fun j _ => (deltaSequence_pos e he j).le)
    (fun j hj => hδ j (d.final_small j hj).1 (by have hh := (d.final_small j hj).2; omega))
  exact mul_le_mul hb hf
    (spine_vertex_nonneg (deltaSequence e) d.finalBlock (fun j _ => (deltaSequence_pos e he j).le))
    (spine_vertex_nonneg (lambdaMajorant α) (spineGapsFrom k d.tail)
      (fun j hj => (lambda_pos α j (spineGapsFrom_pos k d.tail d.chain_order j hj)).le))

/-- Subtracting one from every positive entry preserves the decreasing order. -/
public theorem spine_shift_pairwise (xs : List ℕ)
    (hp : ∀ j ∈ xs, 0 < j) (hd : xs.Pairwise (fun a b : ℕ => b < a)) :
    (xs.map (fun j : ℕ => j - 1)).Pairwise (fun a b : ℕ => b < a) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hh := List.pairwise_cons.mp hd
    simp only [List.map_cons]
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih (fun j hj => hp j (List.mem_cons_of_mem a hj)) hh.2⟩
    intro b hb
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    have hja := hh.1 j hj
    have hjp := hp j (List.mem_cons_of_mem a hj)
    omega

/-- The consecutive gaps do not change under the shift by one. -/
public theorem spine_shift_edges (α : ℝ) (n : ℕ) (ns : List ℕ)
    (hp : ∀ j ∈ n :: ns, 0 < j)
    (hd : (n :: ns).Pairwise (fun a b : ℕ => b < a)) :
    edgeProduct (gapWeight α) (n - 1) (ns.map (fun j : ℕ => j - 1)) =
      vertexProduct (fun j : ℕ => (j : ℝ) ^ α) (spineGapsFrom n ns) := by
  induction ns generalizing n with
  | nil => simp [edgeProduct, vertexProduct, spineGapsFrom]
  | cons a ns ih =>
    have hh := List.pairwise_cons.mp hd
    have ha : a < n := hh.1 a (by simp)
    have ha0 := hp a (by simp)
    have htail : ∀ j ∈ a :: ns, 0 < j := fun j hj => hp j (List.mem_cons_of_mem n hj)
    have hgap : n - 1 - (a - 1) = n - a := by omega
    have hle : a - 1 ≤ n - 1 := by omega
    have hg : gapWeight α (n - 1) (a - 1) = ((n - a : ℕ) : ℝ) ^ α := by
      rw [gapWeight_desc α _ _ hle, ← Nat.cast_sub hle, hgap]
    simp only [List.map_cons, edgeProduct, spineGapsFrom, vertexProduct]
    rw [hg, ih a htail hh.2]

/-- The product over the shifted list is the reciprocal product on the spine. -/
public theorem spine_shift_reciprocal (e : ℕ → ℝ) (xs : List ℕ) :
    chainReciprocalProduct e (xs.map (fun j : ℕ => j - 1)) =
      vertexProduct (fun j : ℕ => 1 / e (j - 1)) xs := by
  induction xs with
  | nil => simp [chainReciprocalProduct, vertexProduct]
  | cons a xs ih =>
    simp only [chainReciprocalProduct, List.map_cons, vertexProduct] at ih ⊢
    rw [ih]

/-- Equation (80), by the list form of Lemma II.1.6. -/
public theorem spine_reciprocal_bound (e : ℕ → ℝ) (α : ℝ) (hα : 0 ≤ α)
    (he : ∀ j : ℕ, 0 < j → 0 < e j)
    (hlower : ∀ j : ℕ, 0 < j → (2 * (j : ℝ)) ^ (-α) ≤ e j)
    (hsub : ∀ p q : ℕ, q < p → 0 < q → e (p - q) ≤ e p + e q)
    (k : ℕ) (hk : 2 ≤ k) (d : DeltaSpine e k k) :
    vertexProduct (fun j : ℕ => 1 / e (j - 1)) (k :: d.tail) ≤
      ((2 : ℝ) ^ (2 * α + 1)) ^ (d.tail.length + 1) *
        ((k - 1 : ℕ) : ℝ) ^ α *
          vertexProduct (fun j : ℕ => (j : ℝ) ^ α) (spineGapsFrom k d.tail) := by
  have hp : ∀ j ∈ k :: d.tail, 0 < j := by
    intro j hj
    have hh := (d.chain_range j hj).1
    omega
  have hp' : ∀ j ∈ (k :: d.tail).map (fun j : ℕ => j - 1), 0 < j := by
    intro j hj
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj
    have hh := (d.chain_range a ha).1
    omega
  have h := chain_product_bound e α he hlower hsub hα _ hp'
    (spine_shift_pairwise (k :: d.tail) hp d.chain_order)
  rw [spine_shift_reciprocal] at h
  have hg : chainGapProduct α ((k :: d.tail).map (fun j : ℕ => j - 1)) =
      ((k - 1 : ℕ) : ℝ) ^ α *
        vertexProduct (fun j : ℕ => (j : ℝ) ^ α) (spineGapsFrom k d.tail) := by
    simp only [chainGapProduct, List.map_cons, edgeProduct, gapWeight_anchor]
    rw [spine_shift_edges α k d.tail hp d.chain_order]
  rw [hg, List.length_map, List.length_cons] at h
  simpa only [mul_assoc] using h

end SiegelMajorant

#print axioms SiegelMajorant.spine_vertex_nonneg
#print axioms SiegelMajorant.spine_vertex_mono
#print axioms SiegelMajorant.spine_block_nonneg
#print axioms SiegelMajorant.spine_blocks_lambda_bound
#print axioms SiegelMajorant.spine_lambda_bound
#print axioms SiegelMajorant.spine_shift_pairwise
#print axioms SiegelMajorant.spine_shift_edges
#print axioms SiegelMajorant.spine_shift_reciprocal
#print axioms SiegelMajorant.spine_reciprocal_bound
