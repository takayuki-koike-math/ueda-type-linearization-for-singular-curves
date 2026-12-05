module

public import SiegelMajorant.FormalGeometricExpansion
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# The formal majorant equation and its coefficient recurrence

Koike's lecture notes v1.2, pp. 207–208, equations (59)–(60).
We group ordered positive compositions by their length, prove the
coefficient recurrence in both directions, and use the triangle inequality
to connect the formal equation to the convergence theorem.
The existence and uniqueness of a normalized formal solution are separate.
-/

open scoped BigOperators

namespace SiegelMajorant

/-- The left side of (59), with zero coefficients in degrees 0 and 1. -/
@[expose] public noncomputable def formalMajorantLHS (e : ℕ → ℝ)
    (A : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (fun n => if 2 ≤ n then e (n - 1) * PowerSeries.coeff n A else 0)

/-- All ordered compositions of n, grouped by length minus two. -/
public theorem formal_partition_union (n : ℕ) :
    (Finset.range (n + 1)).biUnion (fun i => formalPositiveWords (i + 2) n) =
      coefficientPartitions n := by
  classical
  ext xs
  constructor
  · intro hx
    obtain ⟨i, hi, hxs⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hl, hs, hp⟩ := (formalPositiveWords_mem (i + 2) n xs).mp hxs
    exact (coefficient_mem_partitions n xs).mpr ⟨by omega, hs, hp⟩
  · intro hx
    obtain ⟨hl, hs, hp⟩ := (coefficient_mem_partitions n xs).mp hx
    have hlen := delta_length_le_sum xs hp
    apply Finset.mem_biUnion.mpr
    refine ⟨xs.length - 2, Finset.mem_range.mpr (by omega), ?_⟩
    exact (formalPositiveWords_mem (xs.length - 2 + 2) n xs).mpr
      ⟨by omega, hs, hp⟩

/-- Coefficient of the full right-hand side of (59). -/
public theorem formal_weighted_coeff (A : PowerSeries ℝ)
    (h0 : PowerSeries.coeff 0 A = 0) (R M : ℝ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C R * (A ^ 2 * (1 - PowerSeries.C M * A)⁻¹)) =
      weightedCoefficientSum R M (fun j => PowerSeries.coeff j A) n := by
  classical
  have hd : (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint
      (fun i => formalPositiveWords (i + 2) n) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro xs hxi hxj
    have h1 := ((formalPositiveWords_mem (i + 2) n xs).mp hxi).1
    have h2 := ((formalPositiveWords_mem (j + 2) n xs).mp hxj).1
    exact hij (by omega)
  calc
    _ = ∑ i ∈ Finset.range (n + 1),
        R * (M ^ i * PowerSeries.coeff n (A ^ (i + 2))) := by
      rw [PowerSeries.coeff_C_mul, formal_nonlinear_geometric_coeff A h0 M n,
        Finset.mul_sum]
    _ = ∑ i ∈ Finset.range (n + 1), ∑ xs ∈ formalPositiveWords (i + 2) n,
        R * M ^ (xs.length - 2) * vertexProduct (fun j => PowerSeries.coeff j A) xs := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [formal_coeff_pow_positive A h0, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro xs hx
      have hl := ((formalPositiveWords_mem (i + 2) n xs).mp hx).1
      have hlen : xs.length - 2 = i := by omega
      rw [hlen]
      ring
    _ = _ := by
      rw [← Finset.sum_biUnion hd, formal_partition_union, weightedCoefficientSum]

/-- Compositions with at least two positive parts cannot have sum 0 or 1. -/
public theorem weightedCoefficientSum_small (R M : ℝ) (a : ℕ → ℝ)
    (n : ℕ) (hn : n < 2) : weightedCoefficientSum R M a n = 0 := by
  rw [weightedCoefficientSum]
  apply Finset.sum_eq_zero
  intro xs hx
  obtain ⟨hl, hs, hp⟩ := (coefficient_mem_partitions n xs).mp hx
  have h := delta_length_le_sum xs hp
  omega

/-- Equation (59) is equivalent to the exact coefficient recurrence (60). -/
public theorem formal_equation_iff_recurrence (e : ℕ → ℝ) (R M : ℝ)
    (A : PowerSeries ℝ) (h0 : PowerSeries.coeff 0 A = 0) :
    (formalMajorantLHS e A =
      PowerSeries.C R * (A ^ 2 * (1 - PowerSeries.C M * A)⁻¹)) ↔
    (∀ n : ℕ, 2 ≤ n → e (n - 1) * PowerSeries.coeff n A =
      weightedCoefficientSum R M (fun j => PowerSeries.coeff j A) n) := by
  constructor
  · intro h n hn
    have hc := congrArg (fun P : PowerSeries ℝ => PowerSeries.coeff n P) h
    rw [formal_weighted_coeff A h0 R M n, formalMajorantLHS, PowerSeries.coeff_mk,
      if_pos hn] at hc
    exact hc
  · intro h
    apply PowerSeries.ext
    intro n
    rw [formalMajorantLHS, PowerSeries.coeff_mk, formal_weighted_coeff A h0 R M n]
    by_cases hn : 2 ≤ n
    · rw [if_pos hn]
      exact h n hn
    · rw [if_neg hn, weightedCoefficientSum_small R M _ n (by omega)]

/-- Absolute value commutes with the product along a finite list. -/
public theorem formal_vertex_abs (a : ℕ → ℝ) (xs : List ℕ) :
    |vertexProduct a xs| = vertexProduct (fun j => |a j|) xs := by
  induction xs with
  | nil => simp [vertexProduct]
  | cons j xs ih => simp only [vertexProduct, abs_mul, ih]

/-- Triangle inequality for the weighted sum of ordered compositions. -/
public theorem weightedCoefficientSum_abs_le (R M : ℝ) (a : ℕ → ℝ)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (n : ℕ) :
    |weightedCoefficientSum R M a n| ≤
      weightedCoefficientSum R M (fun j => |a j|) n := by
  simp only [weightedCoefficientSum]
  calc
    _ ≤ ∑ xs ∈ coefficientPartitions n,
        |R * M ^ (xs.length - 2) * vertexProduct a xs| := by
      exact Finset.abs_sum_le_sum_abs
        (fun xs : List ℕ => R * M ^ (xs.length - 2) * vertexProduct a xs)
        (coefficientPartitions n)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro xs hx
      rw [abs_mul, abs_of_nonneg (mul_nonneg hR (pow_nonneg hM _)), formal_vertex_abs]

/-- The exact recurrence implies the magnitude recurrence needed for convergence. -/
public theorem formal_equation_magnitude (e : ℕ → ℝ) (R M : ℝ)
    (A : PowerSeries ℝ) (h0 : PowerSeries.coeff 0 A = 0)
    (he : ∀ j : ℕ, 0 < j → 0 < e j) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (h : formalMajorantLHS e A =
      PowerSeries.C R * (A ^ 2 * (1 - PowerSeries.C M * A)⁻¹))
    (n : ℕ) (hn : 2 ≤ n) :
    e (n - 1) * |PowerSeries.coeff n A| ≤
      weightedCoefficientSum R M (fun j => |PowerSeries.coeff j A|) n := by
  have hr := (formal_equation_iff_recurrence e R M A h0).mp h n hn
  have hE : 0 ≤ e (n - 1) := (he _ (by omega)).le
  calc
    _ = |e (n - 1) * PowerSeries.coeff n A| := by rw [abs_mul, abs_of_nonneg hE]
    _ = |weightedCoefficientSum R M (fun j => PowerSeries.coeff j A) n| := by rw [hr]
    _ ≤ _ := weightedCoefficientSum_abs_le R M _ hR hM n

/-- Every normalized real formal solution of (59) has a positive radius,
expressed as absolute summability at some positive real radius. -/
public theorem formal_solution_summable (e : ℕ → ℝ) (α R M : ℝ)
    (he : ∀ j : ℕ, 0 < j → 0 < e j)
    (hlower : ∀ j : ℕ, 0 < j → (2 * (j : ℝ)) ^ (-α) ≤ e j)
    (hsub : ∀ p q : ℕ, q < p → 0 < q → e (p - q) ≤ e p + e q)
    (hα : 0 < α) (hR : 0 < R) (hM : 0 < M)
    (A : PowerSeries ℝ) (h0 : PowerSeries.coeff 0 A = 0)
    (h1 : PowerSeries.coeff 1 A = 1)
    (h : formalMajorantLHS e A =
      PowerSeries.C R * (A ^ 2 * (1 - PowerSeries.C M * A)⁻¹)) :
    ∃ ρ : ℝ, 0 < ρ ∧ Summable (fun n : ℕ => |PowerSeries.coeff n A| * ρ ^ n) := by
  exact general_coeff_summable e (fun j => |PowerSeries.coeff j A|) α R M
    he hlower hsub hα hR hM (by rw [h0, abs_zero]) (fun j _ => abs_nonneg _)
    (by rw [h1, abs_one]) (formal_equation_magnitude e R M A h0 he hR.le hM.le h)

end SiegelMajorant

#print axioms SiegelMajorant.formal_partition_union
#print axioms SiegelMajorant.formal_weighted_coeff
#print axioms SiegelMajorant.weightedCoefficientSum_small
#print axioms SiegelMajorant.formal_equation_iff_recurrence
#print axioms SiegelMajorant.formal_vertex_abs
#print axioms SiegelMajorant.weightedCoefficientSum_abs_le
#print axioms SiegelMajorant.formal_equation_magnitude
#print axioms SiegelMajorant.formal_solution_summable
