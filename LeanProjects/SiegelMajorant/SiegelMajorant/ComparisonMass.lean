module

public import SiegelMajorant.ComparisonRecursion
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite weighted sums for the comparison series

Alternative to the square-root formula (65) in Koike's lecture notes v1.2,
p. 211. We prove a uniform bound for the partial sums at 1/8 directly from
(66). Every ordered composition is counted with its original multiplicity.
No convergence hypothesis or formal power series identity is assumed.
-/

open scoped BigOperators

namespace SiegelMajorant

/-- All words of length r in the alphabet {0,...,n-1}. -/
public def comparisonWords (n : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | r + 1 => (Finset.range n).biUnion
      (fun a => (comparisonWords n r).image (List.cons a))

public theorem comparisonWords_mem (n r : ℕ) (xs : List ℕ) :
    xs ∈ comparisonWords n r ↔ xs.length = r ∧ ∀ j ∈ xs, j < n := by
  induction r generalizing xs with
  | zero =>
    cases xs <;> simp [comparisonWords]
  | succ r ih =>
    constructor
    · intro h
      rw [comparisonWords] at h
      obtain ⟨a, ha, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨ys, hy, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hl, hp⟩ := (ih ys).mp hy
      exact ⟨by simp [hl], fun j hj => by
        rcases List.mem_cons.mp hj with h | h
        · subst j
          exact Finset.mem_range.mp ha
        · exact hp j h⟩
    · rintro ⟨hl, hp⟩
      cases xs with
      | nil => simp at hl
      | cons a ys =>
        have hy : ys.length = r := by simpa using hl
        rw [comparisonWords]
        apply Finset.mem_biUnion.mpr
        refine ⟨a, Finset.mem_range.mpr (hp a (by simp)), ?_⟩
        exact Finset.mem_image.mpr ⟨ys, (ih ys).mpr
          ⟨hy, fun j hj => hp j (List.mem_cons_of_mem a hj)⟩, rfl⟩

/-- The sum of weights over all words of a fixed length is a power. -/
public theorem comparisonWords_sum (n r : ℕ) (w : ℕ → ℝ) :
    (∑ xs ∈ comparisonWords n r, vertexProduct w xs) =
      (∑ j ∈ Finset.range n, w j) ^ r := by
  induction r with
  | zero => simp [comparisonWords, vertexProduct]
  | succ r ih =>
    have hd : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
        (fun a => (comparisonWords n r).image (List.cons a)) := by
      intro a ha b hb hab
      apply Finset.disjoint_left.mpr
      intro xs hxa hxb
      obtain ⟨ys, hy, hya⟩ := Finset.mem_image.mp hxa
      obtain ⟨zs, hz, hzb⟩ := Finset.mem_image.mp hxb
      exact hab (List.cons.inj (hya.trans hzb.symm)).1
    rw [comparisonWords, Finset.sum_biUnion hd]
    calc
      _ = ∑ a ∈ Finset.range n, w a * (∑ j ∈ Finset.range n, w j) ^ r := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_image (show Set.InjOn (List.cons a) ↑(comparisonWords n r) by
          intro x hx y hy hxy
          exact (List.cons.inj hxy).2)]
        simp only [vertexProduct, ← Finset.mul_sum, ih]
      _ = _ := by rw [← Finset.sum_mul, pow_succ]; ring

/-- Powers multiply to the power of the sum of indices. -/
public theorem comparison_vertex_power (q : ℝ) (xs : List ℕ) :
    vertexProduct (fun j => q ^ j) xs = q ^ xs.sum := by
  induction xs with
  | nil => simp [vertexProduct]
  | cons a xs ih => simp only [vertexProduct, List.sum_cons, pow_add, ih]

private theorem comparison_weighted_sum (b : ℕ → ℝ) (q : ℝ) (k : ℕ) :
    coefficientSum b k * q ^ k =
      ∑ xs ∈ coefficientPartitions k, vertexProduct (fun j => b j * q ^ j) xs := by
  simp only [coefficientSum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro xs hx
  rw [coefficient_vertex_mul, comparison_vertex_power,
    ((coefficient_mem_partitions k xs).mp hx).2.1]

/-- Sum over all compositions of degrees at most n. All their parts are < n.
The larger set on the right consists of words grouped by length, not sum. -/
public theorem comparison_compositions_le (w : ℕ → ℝ)
    (hw : ∀ j : ℕ, 0 ≤ w j) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), coefficientSum w k) ≤
      ∑ r ∈ Finset.range (n + 1), (∑ j ∈ Finset.range n, w j) ^ (r + 2) := by
  classical
  let D := (Finset.range (n + 1)).biUnion coefficientPartitions
  let W := (Finset.range (n + 1)).biUnion (fun r => comparisonWords n (r + 2))
  have hd : (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint coefficientPartitions := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro xs hxa hxb
    exact hab (((coefficient_mem_partitions a xs).mp hxa).2.1.symm.trans
      ((coefficient_mem_partitions b xs).mp hxb).2.1)
  have hwdis : (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint
      (fun r => comparisonWords n (r + 2)) := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro xs hxa hxb
    have h1 := ((comparisonWords_mem n (a + 2) xs).mp hxa).1
    have h2 := ((comparisonWords_mem n (b + 2) xs).mp hxb).1
    exact hab (by omega)
  have hsub : D ⊆ W := by
    intro xs hx
    obtain ⟨k, hk, hxs⟩ := Finset.mem_biUnion.mp hx
    have hkn : k < n + 1 := Finset.mem_range.mp hk
    obtain ⟨hl, hs, hp⟩ := (coefficient_mem_partitions k xs).mp hxs
    have hlen := delta_length_le_sum xs hp
    apply Finset.mem_biUnion.mpr
    refine ⟨xs.length - 2, Finset.mem_range.mpr (by omega), ?_⟩
    apply (comparisonWords_mem n (xs.length - 2 + 2) xs).mpr
    exact ⟨by omega, fun j hj => by
      have h := (coefficient_part_lt k xs hxs j hj).2
      omega⟩
  calc
    _ = ∑ xs ∈ D, vertexProduct w xs := by
      simp only [coefficientSum]
      exact (Finset.sum_biUnion hd).symm
    _ ≤ ∑ xs ∈ W, vertexProduct w xs :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun xs _ _ =>
        spine_vertex_nonneg w xs (fun j _ => hw j))
    _ = _ := by
      dsimp only [W]
      rw [Finset.sum_biUnion hwdis]
      exact Finset.sum_congr rfl (fun r _ => comparisonWords_sum n (r + 2) w)

/-- The partial sum of B at 1/8, with indices 0,...,n-1. -/
@[expose] public noncomputable def comparisonMass (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, comparisonSequence j * (1 / 8 : ℝ) ^ j

private theorem coefficientSum_small (b : ℕ → ℝ) (k : ℕ) (hk : k < 2) :
    coefficientSum b k = 0 := by
  rw [coefficientSum]
  apply Finset.sum_eq_zero
  intro xs hx
  obtain ⟨hl, hs, hp⟩ := (coefficient_mem_partitions k xs).mp hx
  have h := delta_length_le_sum xs hp
  omega

private theorem comparison_weighted_recurrence (k : ℕ) :
    comparisonSequence k * (1 / 8 : ℝ) ^ k =
      (if k = 1 then (1 / 8 : ℝ) else 0) +
        coefficientSum (fun j => comparisonSequence j * (1 / 8 : ℝ) ^ j) k := by
  by_cases h : k < 2
  · have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with hk | hk <;> subst k
    · simp [comparisonSequence_zero, coefficientSum_small _ 0 (by omega)]
    · norm_num [comparisonSequence_one, coefficientSum_small _ 1 (by omega)]
  · have h2 : 2 ≤ k := by omega
    have h1 : k ≠ 1 := by omega
    rw [comparisonSequence_eq k h2]
    simp only [h1, ite_false, zero_add]
    exact comparison_weighted_sum comparisonSequence (1 / 8) k

private theorem comparison_quarter_geom (n : ℕ) :
    (∑ r ∈ Finset.range n, (1 / 4 : ℝ) ^ (r + 2)) =
      (1 / 12 : ℝ) * (1 - (1 / 4 : ℝ) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [pow_add, pow_succ]
    ring

/-- Direct uniform bound for all partial sums, using only the verified
comparison recurrence. This is sufficient for a positive convergence radius. -/
public theorem comparisonMass_bound (n : ℕ) : comparisonMass n ≤ 1 / 4 := by
  induction n with
  | zero => norm_num [comparisonMass]
  | succ n ih =>
    let w : ℕ → ℝ := fun j => comparisonSequence j * (1 / 8 : ℝ) ^ j
    have hw : ∀ j : ℕ, 0 ≤ w j := fun j => mul_nonneg
      (comparisonSequence_nonneg j) (pow_nonneg (by norm_num) _)
    have hm : 0 ≤ comparisonMass n := Finset.sum_nonneg (fun j _ => hw j)
    have hlinear : (∑ k ∈ Finset.range (n + 1),
        if k = 1 then (1 / 8 : ℝ) else 0) ≤ 1 / 8 := by
      classical
      by_cases h : 1 ∈ Finset.range (n + 1)
      · rw [Finset.sum_eq_single_of_mem 1 h (fun j _ hj => by simp [hj])] <;> norm_num
      · have hz : (∑ k ∈ Finset.range (n + 1),
            if k = 1 then (1 / 8 : ℝ) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hj1 : j ≠ 1 := fun he => h (he ▸ hj)
          simp [hj1]
        rw [hz]
        norm_num
    have hcomp := comparison_compositions_le w hw n
    have hgeom : (∑ r ∈ Finset.range (n + 1), comparisonMass n ^ (r + 2)) ≤ 1 / 12 := by
      calc
        _ ≤ ∑ r ∈ Finset.range (n + 1), (1 / 4 : ℝ) ^ (r + 2) := by
          exact Finset.sum_le_sum (fun r _ => pow_le_pow_left₀ hm ih _)
        _ = (1 / 12 : ℝ) * (1 - (1 / 4 : ℝ) ^ (n + 1)) := comparison_quarter_geom _
        _ ≤ _ := by
          have hp : 0 ≤ (1 / 4 : ℝ) ^ (n + 1) := pow_nonneg (by norm_num) _
          linarith
    have hcomp' : (∑ k ∈ Finset.range (n + 1), coefficientSum w k) ≤ 1 / 12 :=
      le_trans hcomp hgeom
    calc
      comparisonMass (n + 1) = ∑ k ∈ Finset.range (n + 1),
          ((if k = 1 then (1 / 8 : ℝ) else 0) + coefficientSum w k) := by
        rw [comparisonMass]
        exact Finset.sum_congr rfl (fun k _ => comparison_weighted_recurrence k)
      _ = (∑ k ∈ Finset.range (n + 1), if k = 1 then (1 / 8 : ℝ) else 0) +
          ∑ k ∈ Finset.range (n + 1), coefficientSum w k := Finset.sum_add_distrib
      _ ≤ 1 / 8 + 1 / 12 := add_le_add hlinear hcomp'
      _ ≤ _ := by norm_num

end SiegelMajorant

#print axioms SiegelMajorant.comparisonWords_mem
#print axioms SiegelMajorant.comparisonWords_sum
#print axioms SiegelMajorant.comparison_vertex_power
#print axioms SiegelMajorant.comparison_compositions_le
#print axioms SiegelMajorant.comparisonMass_bound
