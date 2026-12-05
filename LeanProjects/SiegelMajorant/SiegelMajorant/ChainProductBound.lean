module

public import SiegelMajorant.DeletionBounds

/-!
# The deletion induction for the small-divisor product

List formulation of Lemma II.1.6, equation (69), in Koike's lecture
notes, version 1.2, pp. 212–213. The exponent and constant are unchanged.
The empty list is included as a convenient induction base.
-/

namespace SiegelMajorant

/-- Deleting one entry preserves strict decreasing order. -/
public theorem decreasing_delete (pre post : List ℕ) (b : ℕ)
    (h : (pre ++ b :: post).Pairwise (fun a c => c < a)) :
    (pre ++ post).Pairwise (fun a c => c < a) := by
  obtain ⟨hp, ht, hc⟩ := List.pairwise_append.mp h
  apply List.pairwise_append.mpr
  refine ⟨hp, (List.pairwise_cons.mp ht).2, ?_⟩
  intro a ha c hc'
  exact hc a ha c (List.mem_cons_of_mem b hc')

/-- Removing a least-weight first vertex, with either the initial anchor
0 or a preceding positive vertex as anchor. -/
private theorem edge_delete_head
    (e : ℕ → ℝ) (α : ℝ)
    (he : ∀ n : ℕ, 0 < n → 0 < e n)
    (hlower : ∀ n : ℕ, 0 < n → (2 * (n : ℝ)) ^ (-α) ≤ e n)
    (hsub : ∀ p q : ℕ, q < p → 0 < q → e (p - q) ≤ e p + e q)
    (hα : 0 ≤ α) (p b : ℕ) (post : List ℕ)
    (hpos : ∀ a ∈ b :: post, 0 < a)
    (hdec : (b :: post).Pairwise (fun a c => c < a))
    (hmin : ∀ a ∈ b :: post, 1 / e b ≤ 1 / e a)
    (hprev : p = 0 ∨ (b < p ∧ 1 / e b ≤ 1 / e p)) :
    (1 / e b) * edgeProduct (gapWeight α) p post ≤
      (2 : ℝ) ^ (2 * α + 1) * edgeProduct (gapWeight α) p (b :: post) := by
  have hb : 0 < b := hpos b (by simp)
  have hz : 0 ≤ 1 / e b := div_nonneg zero_le_one (he b hb).le
  cases post with
  | nil =>
    simp only [edgeProduct, mul_one]
    rcases hprev with hp | ⟨hpb, hminp⟩
    · subst p
      exact singleton_delete_cost b α _ hα (reciprocal_bound e α he hlower b hb)
    · have hp := pair_min_real_gap e α he hlower hsub p b hpb hb
      rw [min_eq_right hminp] at hp
      exact tail_delete_cost p b α _ hpb hα hp
  | cons c cs =>
    have hc : 0 < c := hpos c (by simp)
    have hbc : c < b := (List.pairwise_cons.mp hdec).1 c (by simp)
    have hminc : 1 / e b ≤ 1 / e c := hmin c (by simp)
    have hnext := pair_min_real_gap e α he hlower hsub b c hbc hc
    rw [min_eq_left hminc] at hnext
    have hcost : (1 / e b) * gapWeight α p c ≤
        (2 : ℝ) ^ (2 * α + 1) * gapWeight α p b * gapWeight α b c := by
      rcases hprev with hp | ⟨hpb, hminp⟩
      · subst p
        exact head_delete_cost b c α _ hbc hα hz hnext
      · have hp := pair_min_real_gap e α he hlower hsub p b hpb hb
        rw [min_eq_right hminp] at hp
        exact interior_delete_cost p b c α _ hpb hbc hα hp hnext
    have hrest : 0 ≤ edgeProduct (gapWeight α) c cs := by
      apply edgeProduct_nonneg
      intro i j
      exact Real.rpow_nonneg (abs_nonneg _) α
    change (1 / e b) * (gapWeight α p c * edgeProduct (gapWeight α) c cs) ≤
      (2 : ℝ) ^ (2 * α + 1) *
        (gapWeight α p b * (gapWeight α b c * edgeProduct (gapWeight α) c cs))
    calc
      _ = ((1 / e b) * gapWeight α p c) * edgeProduct (gapWeight α) c cs := by ac_rfl
      _ ≤ ((2 : ℝ) ^ (2 * α + 1) * gapWeight α p b * gapWeight α b c) *
          edgeProduct (gapWeight α) c cs := mul_le_mul_of_nonneg_right hcost hrest
      _ = _ := by ac_rfl

/-- The local deletion estimate extends along any preceding part of the list. -/
public theorem chain_edge_delete_cost
    (e : ℕ → ℝ) (α : ℝ)
    (he : ∀ n : ℕ, 0 < n → 0 < e n)
    (hlower : ∀ n : ℕ, 0 < n → (2 * (n : ℝ)) ^ (-α) ≤ e n)
    (hsub : ∀ p q : ℕ, q < p → 0 < q → e (p - q) ≤ e p + e q)
    (hα : 0 ≤ α) (p b : ℕ) (pre post : List ℕ)
    (hpos : ∀ a ∈ pre ++ b :: post, 0 < a)
    (hdec : (pre ++ b :: post).Pairwise (fun a c => c < a))
    (hmin : ∀ a ∈ pre ++ b :: post, 1 / e b ≤ 1 / e a)
    (hprev : p = 0 ∨ (b < p ∧ 1 / e b ≤ 1 / e p)) :
    (1 / e b) * edgeProduct (gapWeight α) p (pre ++ post) ≤
      (2 : ℝ) ^ (2 * α + 1) * edgeProduct (gapWeight α) p (pre ++ b :: post) := by
  induction pre generalizing p with
  | nil =>
    exact edge_delete_head e α he hlower hsub hα p b post hpos hdec hmin hprev
  | cons a pre ih =>
    have hparts := List.pairwise_cons.mp hdec
    have hba : b < a := hparts.1 b (by simp)
    have hmina : 1 / e b ≤ 1 / e a := hmin a (by simp)
    have hpos' : ∀ x ∈ pre ++ b :: post, 0 < x := by
      intro x hx
      exact hpos x (List.mem_cons_of_mem a hx)
    have hmin' : ∀ x ∈ pre ++ b :: post, 1 / e b ≤ 1 / e x := by
      intro x hx
      exact hmin x (List.mem_cons_of_mem a hx)
    have hlocal := ih a hpos' hparts.2 hmin' (Or.inr ⟨hba, hmina⟩)
    have hw : 0 ≤ gapWeight α p a := Real.rpow_nonneg (abs_nonneg _) α
    change (1 / e b) * (gapWeight α p a * edgeProduct (gapWeight α) a (pre ++ post)) ≤
      (2 : ℝ) ^ (2 * α + 1) *
        (gapWeight α p a * edgeProduct (gapWeight α) a (pre ++ b :: post))
    calc
      _ = gapWeight α p a * ((1 / e b) * edgeProduct (gapWeight α) a (pre ++ post)) := by ac_rfl
      _ ≤ gapWeight α p a * ((2 : ℝ) ^ (2 * α + 1) *
          edgeProduct (gapWeight α) a (pre ++ b :: post)) := mul_le_mul_of_nonneg_left hlocal hw
      _ = _ := by ac_rfl

/-- The small-divisor product estimate, in list form.
For `[m₀, ..., mᵣ]`, the chain gap product starts with `m₀ ^ α` and then
has one factor for each consecutive gap. -/
public theorem chain_product_bound
    (e : ℕ → ℝ) (α : ℝ)
    (he : ∀ n : ℕ, 0 < n → 0 < e n)
    (hlower : ∀ n : ℕ, 0 < n → (2 * (n : ℝ)) ^ (-α) ≤ e n)
    (hsub : ∀ p q : ℕ, q < p → 0 < q → e (p - q) ≤ e p + e q)
    (hα : 0 ≤ α) (xs : List ℕ)
    (hpos : ∀ a ∈ xs, 0 < a)
    (hdec : xs.Pairwise (fun a c => c < a)) :
    chainReciprocalProduct e xs ≤
      ((2 : ℝ) ^ (2 * α + 1)) ^ xs.length * chainGapProduct α xs := by
  have hk : 0 ≤ (2 : ℝ) ^ (2 * α + 1) := Real.rpow_nonneg zero_le_two _
  have aux : ∀ (n : ℕ) (ys : List ℕ), ys.length ≤ n →
      (∀ a ∈ ys, 0 < a) → ys.Pairwise (fun a c => c < a) →
      chainReciprocalProduct e ys ≤
        ((2 : ℝ) ^ (2 * α + 1)) ^ ys.length * chainGapProduct α ys := by
    intro n
    induction n with
    | zero =>
      intro ys hlen hypos hydec
      cases ys with
      | nil => simp [chainReciprocalProduct, vertexProduct, chainGapProduct, edgeProduct]
      | cons a ys => simp at hlen
    | succ n ih =>
      intro ys hlen hypos hydec
      by_cases hnil : ys = []
      · subst ys
        simp [chainReciprocalProduct, vertexProduct, chainGapProduct, edgeProduct]
      · obtain ⟨pre, b, post, hs, hm⟩ := exists_least_split (fun i => 1 / e i) ys hnil
        subst ys
        have hb : 0 < b := hypos b (by simp)
        have hz : 0 ≤ 1 / e b := div_nonneg zero_le_one (he b hb).le
        have hlenEq : (pre ++ b :: post).length = (pre ++ post).length + 1 := by
          simp only [List.length_append, List.length_cons, Nat.add_succ]
        have hlen' : (pre ++ post).length ≤ n := by
          rw [hlenEq] at hlen
          exact Nat.le_of_succ_le_succ hlen
        have hypos' : ∀ a ∈ pre ++ post, 0 < a := by
          intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · exact hypos a (List.mem_append.mpr (Or.inl ha))
          · exact hypos a (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem b ha)))
        have hshort := ih (pre ++ post) hlen' hypos' (decreasing_delete pre post b hydec)
        have hcost : (1 / e b) * chainGapProduct α (pre ++ post) ≤
            (2 : ℝ) ^ (2 * α + 1) * chainGapProduct α (pre ++ b :: post) :=
          chain_edge_delete_cost e α he hlower hsub hα 0 b pre post hypos hydec hm (Or.inl rfl)
        have hv : chainReciprocalProduct e (pre ++ b :: post) =
            (1 / e b) * chainReciprocalProduct e (pre ++ post) :=
          vertexProduct_delete (fun i => 1 / e i) b pre post
        rw [hv, hlenEq, pow_succ]
        calc
          _ ≤ (1 / e b) * (((2 : ℝ) ^ (2 * α + 1)) ^ (pre ++ post).length *
              chainGapProduct α (pre ++ post)) := mul_le_mul_of_nonneg_left hshort hz
          _ = ((2 : ℝ) ^ (2 * α + 1)) ^ (pre ++ post).length *
              ((1 / e b) * chainGapProduct α (pre ++ post)) := by ac_rfl
          _ ≤ ((2 : ℝ) ^ (2 * α + 1)) ^ (pre ++ post).length *
              ((2 : ℝ) ^ (2 * α + 1) * chainGapProduct α (pre ++ b :: post)) :=
            mul_le_mul_of_nonneg_left hcost (pow_nonneg hk _)
          _ = _ := by ac_rfl
  exact aux xs.length xs le_rfl hpos hdec

end SiegelMajorant

#print axioms SiegelMajorant.decreasing_delete
#print axioms SiegelMajorant.chain_edge_delete_cost
#print axioms SiegelMajorant.chain_product_bound
