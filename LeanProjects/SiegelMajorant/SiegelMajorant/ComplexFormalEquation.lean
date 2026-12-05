module

public import SiegelMajorant.FormalSolutionConstruction
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Ring

/-!
# Complex coefficients in the formal Siegel majorant equation

Koike's lecture notes v1.2, pp. 207–208, equations (59) and (60).
This file transfers the algebraic coefficient calculation to complex
coefficients without modifying the verified real-coefficient modules.
The finite sets of ordered compositions are reused unchanged.
Here the scalar parameters are allowed to be complex; the intended
positive real parameters will be embedded into the complex numbers later.
No analytic convergence is assumed or proved in this file.
-/

open scoped BigOperators

namespace SiegelMajorant

/-- Product of complex weights over a list of indices. -/
@[expose] public noncomputable def complexVertexProduct (f : ℕ → ℂ) : List ℕ → ℂ
  | [] => 1
  | a :: xs => f a * complexVertexProduct f xs

/-- The weighted sum of ordered compositions with complex coefficients. -/
@[expose] public noncomputable def complexWeightedCoefficientSum
    (R M : ℂ) (a : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ xs ∈ coefficientPartitions k, R * M ^ (xs.length - 2) * complexVertexProduct a xs

/-- A coefficient of A^r is a sum over ordered lists, by Cauchy multiplication. -/
public theorem complex_formal_coeff_pow_words (A : PowerSeries ℂ) (r n : ℕ) :
    PowerSeries.coeff n (A ^ r) =
      ∑ xs ∈ formalPowerWords r n, complexVertexProduct (fun j => PowerSeries.coeff j A) xs := by
  induction r generalizing n with
  | zero =>
    by_cases hn : n = 0
    · subst n
      simp [formalPowerWords, complexVertexProduct]
    · simp [formalPowerWords, PowerSeries.coeff_one, hn, Ne.symm hn]
  | succ r ih =>
    have hd : (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint
        (fun j => (formalPowerWords r (n - j)).image (List.cons j)) := by
      intro a ha b hb hab
      apply Finset.disjoint_left.mpr
      intro xs hxa hxb
      obtain ⟨ys, hy, hya⟩ := Finset.mem_image.mp hxa
      obtain ⟨zs, hz, hzb⟩ := Finset.mem_image.mp hxb
      exact hab (List.cons.inj (hya.trans hzb.symm)).1
    rw [pow_succ', PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (fun p : ℕ × ℕ => PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 (A ^ r)) n]
    rw [formalPowerWords, Finset.sum_biUnion hd]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_image (show Set.InjOn (List.cons j) ↑(formalPowerWords r (n - j)) by
      intro x hx y hy hxy
      exact (List.cons.inj hxy).2)]
    simp only [complexVertexProduct, ← Finset.mul_sum, ← ih]

/-- A product with a zero index vanishes when the zeroth coefficient vanishes. -/
public theorem complex_formal_vertex_zero (a : ℕ → ℂ) (h0 : a 0 = 0)
    (xs : List ℕ) (hx : 0 ∈ xs) : complexVertexProduct a xs = 0 := by
  induction xs with
  | nil => simp at hx
  | cons j ys ih =>
    rcases List.mem_cons.mp hx with h | h
    · subst j
      simp [complexVertexProduct, h0]
    · simp [complexVertexProduct, ih h]


/-- With A(0)=0, only positive indices contribute to a coefficient of A^r. -/
public theorem complex_formal_coeff_pow_positive (A : PowerSeries ℂ)
    (h0 : PowerSeries.coeff 0 A = 0) (r n : ℕ) :
    PowerSeries.coeff n (A ^ r) =
      ∑ xs ∈ formalPositiveWords r n, complexVertexProduct (fun j => PowerSeries.coeff j A) xs := by
  classical
  rw [complex_formal_coeff_pow_words, formalPositiveWords, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro xs hx
  by_cases hpos : ∀ j ∈ xs, 0 < j
  · rw [if_pos hpos]
  · have hz : 0 ∈ xs := by
      by_contra hnot
      apply hpos
      intro j hj
      by_contra hjpos
      have hj0 : j = 0 := by omega
      exact hnot (hj0 ▸ hj)
    rw [complex_formal_vertex_zero (fun j => PowerSeries.coeff j A) h0 xs hz]
    simp [hpos]

/-- Powers of a series of zero constant term have no coefficients below their exponent. -/
public theorem complex_formal_coeff_pow_vanish (A : PowerSeries ℂ)
    (h0 : PowerSeries.coeff 0 A = 0) (r n : ℕ) (h : n < r) :
    PowerSeries.coeff n (A ^ r) = 0 := by
  rw [complex_formal_coeff_pow_positive A h0]
  apply Finset.sum_eq_zero
  intro xs hx
  obtain ⟨hl, hs, hp⟩ := (formalPositiveWords_mem r n xs).mp hx
  have hlen := delta_length_le_sum xs hp
  omega

/-- Multiplication by a sufficiently high power of a zero-constant series
cannot contribute to the coefficient of degree n. -/
public theorem complex_formal_high_power_mul_coeff (B F : PowerSeries ℂ)
    (h0 : PowerSeries.coeff 0 B = 0) (N n : ℕ) (hn : n < N) :
    PowerSeries.coeff n (B ^ N * F) = 0 := by
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have hsum := Finset.mem_antidiagonal.mp hp
  have hlt : p.1 < N := by omega
  rw [complex_formal_coeff_pow_vanish B h0 N p.1 hlt, zero_mul]

/-- A finite geometric identity for any solution of F = Q + B * F. -/
public theorem complex_formal_geometric_truncation (B Q F : PowerSeries ℂ)
    (h : F = Q + B * F) (N : ℕ) :
    F = (∑ i ∈ Finset.range N, B ^ i * Q) + B ^ N * F := by
  induction N with
  | zero => simp
  | succ N ih =>
    calc
      F = (∑ i ∈ Finset.range N, B ^ i * Q) + B ^ N * F := ih
      _ = (∑ i ∈ Finset.range N, B ^ i * Q) + B ^ N * (Q + B * F) :=
        congrArg (fun z : PowerSeries ℂ =>
          (∑ i ∈ Finset.range N, B ^ i * Q) + B ^ N * z) h
      _ = (∑ i ∈ Finset.range (N + 1), B ^ i * Q) + B ^ (N + 1) * F := by
        rw [Finset.sum_range_succ, pow_succ]
        ring

/-- The coefficient of the finite remainder vanishes at a sufficiently low degree. -/
public theorem complex_formal_geometric_truncation_coeff (B Q F : PowerSeries ℂ)
    (h0 : PowerSeries.coeff 0 B = 0) (h : F = Q + B * F) (n : ℕ) :
    PowerSeries.coeff n F =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff n (B ^ i * Q) := by
  have ht := congrArg (fun P : PowerSeries ℂ => PowerSeries.coeff n P)
    (complex_formal_geometric_truncation B Q F h (n + 1))
  simpa only [map_add, map_sum,
    complex_formal_high_power_mul_coeff B F h0 (n + 1) n (Nat.lt_succ_self n), add_zero] using ht

/-- A zero-constant series gives a denominator with constant coefficient one. -/
public theorem complex_formal_one_sub_inverse_step (B : PowerSeries ℂ)
    (h0 : PowerSeries.coeff 0 B = 0) :
    (1 - B)⁻¹ = 1 + B * (1 - B)⁻¹ := by
  have hc : PowerSeries.constantCoeff B = 0 :=
    (PowerSeries.coeff_zero_eq_constantCoeff_apply B).symm.trans h0
  have hn : PowerSeries.constantCoeff (1 - B) ≠ 0 := by
    rw [map_sub, map_one, hc, sub_zero]
    exact one_ne_zero
  have hi := PowerSeries.mul_inv_cancel (1 - B) hn
  calc
    (1 - B)⁻¹ = (1 - B) * (1 - B)⁻¹ + B * (1 - B)⁻¹ := by ring
    _ = 1 + B * (1 - B)⁻¹ := by rw [hi]

/-- Formal geometric series, coefficient by coefficient. -/
public theorem complex_formal_inverse_geometric_coeff (B : PowerSeries ℂ)
    (h0 : PowerSeries.coeff 0 B = 0) (n : ℕ) :
    PowerSeries.coeff n ((1 - B)⁻¹) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff n (B ^ i) := by
  simpa only [mul_one] using
    (complex_formal_geometric_truncation_coeff B 1 ((1 - B)⁻¹) h0
      (complex_formal_one_sub_inverse_step B h0) n)

/-- The nonlinear expression in equation (59), before the scalar factor R. -/
public theorem complex_formal_nonlinear_geometric_coeff (A : PowerSeries ℂ)
    (h0 : PowerSeries.coeff 0 A = 0) (M : ℂ) (n : ℕ) :
    PowerSeries.coeff n (A ^ 2 * (1 - PowerSeries.C M * A)⁻¹) =
      ∑ i ∈ Finset.range (n + 1), M ^ i * PowerSeries.coeff n (A ^ (i + 2)) := by
  let B : PowerSeries ℂ := PowerSeries.C M * A
  let F : PowerSeries ℂ := A ^ 2 * (1 - B)⁻¹
  have hB : PowerSeries.coeff 0 B = 0 := by
    dsimp only [B]
    rw [PowerSeries.coeff_C_mul, h0, mul_zero]
  have hstep : F = A ^ 2 + B * F := by
    dsimp only [F]
    calc
      A ^ 2 * (1 - B)⁻¹ = A ^ 2 * (1 + B * (1 - B)⁻¹) :=
        congrArg (fun z : PowerSeries ℂ => A ^ 2 * z)
          (complex_formal_one_sub_inverse_step B hB)
      _ = A ^ 2 + B * (A ^ 2 * (1 - B)⁻¹) := by ring
  change PowerSeries.coeff n F = _
  rw [complex_formal_geometric_truncation_coeff B (A ^ 2) F hB hstep n]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only [B]
  rw [mul_pow, ← map_pow, mul_assoc, ← pow_add, PowerSeries.coeff_C_mul]

/-- The left side of (59), with zero coefficients in degrees 0 and 1. -/
@[expose] public noncomputable def complexFormalMajorantLHS (e : ℕ → ℂ)
    (A : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => if 2 ≤ n then e (n - 1) * PowerSeries.coeff n A else 0)


/-- Coefficient of the full right-hand side of (59). -/
public theorem complex_formal_weighted_coeff (A : PowerSeries ℂ)
    (h0 : PowerSeries.coeff 0 A = 0) (R M : ℂ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C R * (A ^ 2 * (1 - PowerSeries.C M * A)⁻¹)) =
      complexWeightedCoefficientSum R M (fun j => PowerSeries.coeff j A) n := by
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
      rw [PowerSeries.coeff_C_mul, complex_formal_nonlinear_geometric_coeff A h0 M n,
        Finset.mul_sum]
    _ = ∑ i ∈ Finset.range (n + 1), ∑ xs ∈ formalPositiveWords (i + 2) n,
        R * M ^ (xs.length - 2) * complexVertexProduct (fun j => PowerSeries.coeff j A) xs := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [complex_formal_coeff_pow_positive A h0, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro xs hx
      have hl := ((formalPositiveWords_mem (i + 2) n xs).mp hx).1
      have hlen : xs.length - 2 = i := by omega
      rw [hlen]
      ring
    _ = _ := by
      rw [← Finset.sum_biUnion hd, formal_partition_union, complexWeightedCoefficientSum]

/-- Compositions with at least two positive parts cannot have sum 0 or 1. -/
public theorem complex_weightedCoefficientSum_small (R M : ℂ) (a : ℕ → ℂ)
    (n : ℕ) (hn : n < 2) : complexWeightedCoefficientSum R M a n = 0 := by
  rw [complexWeightedCoefficientSum]
  apply Finset.sum_eq_zero
  intro xs hx
  obtain ⟨hl, hs, hp⟩ := (coefficient_mem_partitions n xs).mp hx
  have h := delta_length_le_sum xs hp
  omega

/-- Equation (59) is equivalent to the exact coefficient recurrence (60). -/
public theorem complex_formal_equation_iff_recurrence (e : ℕ → ℂ) (R M : ℂ)
    (A : PowerSeries ℂ) (h0 : PowerSeries.coeff 0 A = 0) :
    (complexFormalMajorantLHS e A =
      PowerSeries.C R * (A ^ 2 * (1 - PowerSeries.C M * A)⁻¹)) ↔
    (∀ n : ℕ, 2 ≤ n → e (n - 1) * PowerSeries.coeff n A =
      complexWeightedCoefficientSum R M (fun j => PowerSeries.coeff j A) n) := by
  constructor
  · intro h n hn
    have hc := congrArg (fun P : PowerSeries ℂ => PowerSeries.coeff n P) h
    rw [complex_formal_weighted_coeff A h0 R M n, complexFormalMajorantLHS, PowerSeries.coeff_mk,
      if_pos hn] at hc
    exact hc
  · intro h
    apply PowerSeries.ext
    intro n
    rw [complexFormalMajorantLHS, PowerSeries.coeff_mk, complex_formal_weighted_coeff A h0 R M n]
    by_cases hn : 2 ≤ n
    · rw [if_pos hn]
      exact h n hn
    · rw [if_neg hn, complex_weightedCoefficientSum_small R M _ n (by omega)]


end SiegelMajorant

#print axioms SiegelMajorant.complex_formal_coeff_pow_words
#print axioms SiegelMajorant.complex_formal_vertex_zero
#print axioms SiegelMajorant.complex_formal_coeff_pow_positive
#print axioms SiegelMajorant.complex_formal_coeff_pow_vanish
#print axioms SiegelMajorant.complex_formal_high_power_mul_coeff
#print axioms SiegelMajorant.complex_formal_geometric_truncation
#print axioms SiegelMajorant.complex_formal_geometric_truncation_coeff
#print axioms SiegelMajorant.complex_formal_one_sub_inverse_step
#print axioms SiegelMajorant.complex_formal_inverse_geometric_coeff
#print axioms SiegelMajorant.complex_formal_nonlinear_geometric_coeff
#print axioms SiegelMajorant.complex_formal_weighted_coeff
#print axioms SiegelMajorant.complex_weightedCoefficientSum_small
#print axioms SiegelMajorant.complex_formal_equation_iff_recurrence
