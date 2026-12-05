module

public import SiegelMajorant.FormalPowerCoefficients
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

/-!
# Formal geometric expansion for the Siegel majorant equation

We use finite geometric identities and vanishing coefficients of the
remainder. No analytic convergence is assumed. The coefficient sum
below includes harmless zero terms beyond the degree being extracted.
-/

open scoped BigOperators

namespace SiegelMajorant

/-- Multiplication by a sufficiently high power of a zero-constant series
cannot contribute to the coefficient of degree n. -/
public theorem formal_high_power_mul_coeff (B F : PowerSeries ℝ)
    (h0 : PowerSeries.coeff 0 B = 0) (N n : ℕ) (hn : n < N) :
    PowerSeries.coeff n (B ^ N * F) = 0 := by
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have hsum := Finset.mem_antidiagonal.mp hp
  have hlt : p.1 < N := by omega
  rw [formal_coeff_pow_vanish B h0 N p.1 hlt, zero_mul]

/-- A finite geometric identity for any solution of F = Q + B * F. -/
public theorem formal_geometric_truncation (B Q F : PowerSeries ℝ)
    (h : F = Q + B * F) (N : ℕ) :
    F = (∑ i ∈ Finset.range N, B ^ i * Q) + B ^ N * F := by
  induction N with
  | zero => simp
  | succ N ih =>
    calc
      F = (∑ i ∈ Finset.range N, B ^ i * Q) + B ^ N * F := ih
      _ = (∑ i ∈ Finset.range N, B ^ i * Q) + B ^ N * (Q + B * F) :=
        congrArg (fun z : PowerSeries ℝ =>
          (∑ i ∈ Finset.range N, B ^ i * Q) + B ^ N * z) h
      _ = (∑ i ∈ Finset.range (N + 1), B ^ i * Q) + B ^ (N + 1) * F := by
        rw [Finset.sum_range_succ, pow_succ]
        ring

/-- The coefficient of the finite remainder vanishes at a sufficiently low degree. -/
public theorem formal_geometric_truncation_coeff (B Q F : PowerSeries ℝ)
    (h0 : PowerSeries.coeff 0 B = 0) (h : F = Q + B * F) (n : ℕ) :
    PowerSeries.coeff n F =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff n (B ^ i * Q) := by
  have ht := congrArg (fun P : PowerSeries ℝ => PowerSeries.coeff n P)
    (formal_geometric_truncation B Q F h (n + 1))
  simpa only [map_add, map_sum,
    formal_high_power_mul_coeff B F h0 (n + 1) n (Nat.lt_succ_self n), add_zero] using ht

/-- A zero-constant series gives a denominator with constant coefficient one. -/
public theorem formal_one_sub_inverse_step (B : PowerSeries ℝ)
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
public theorem formal_inverse_geometric_coeff (B : PowerSeries ℝ)
    (h0 : PowerSeries.coeff 0 B = 0) (n : ℕ) :
    PowerSeries.coeff n ((1 - B)⁻¹) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff n (B ^ i) := by
  simpa only [mul_one] using
    (formal_geometric_truncation_coeff B 1 ((1 - B)⁻¹) h0
      (formal_one_sub_inverse_step B h0) n)

/-- The nonlinear expression in equation (59), before the scalar factor R. -/
public theorem formal_nonlinear_geometric_coeff (A : PowerSeries ℝ)
    (h0 : PowerSeries.coeff 0 A = 0) (M : ℝ) (n : ℕ) :
    PowerSeries.coeff n (A ^ 2 * (1 - PowerSeries.C M * A)⁻¹) =
      ∑ i ∈ Finset.range (n + 1), M ^ i * PowerSeries.coeff n (A ^ (i + 2)) := by
  let B : PowerSeries ℝ := PowerSeries.C M * A
  let F : PowerSeries ℝ := A ^ 2 * (1 - B)⁻¹
  have hB : PowerSeries.coeff 0 B = 0 := by
    dsimp only [B]
    rw [PowerSeries.coeff_C_mul, h0, mul_zero]
  have hstep : F = A ^ 2 + B * F := by
    dsimp only [F]
    calc
      A ^ 2 * (1 - B)⁻¹ = A ^ 2 * (1 + B * (1 - B)⁻¹) :=
        congrArg (fun z : PowerSeries ℝ => A ^ 2 * z)
          (formal_one_sub_inverse_step B hB)
      _ = A ^ 2 + B * (A ^ 2 * (1 - B)⁻¹) := by ring
  change PowerSeries.coeff n F = _
  rw [formal_geometric_truncation_coeff B (A ^ 2) F hB hstep n]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only [B]
  rw [mul_pow, ← map_pow, mul_assoc, ← pow_add, PowerSeries.coeff_C_mul]

end SiegelMajorant

#print axioms SiegelMajorant.formal_high_power_mul_coeff
#print axioms SiegelMajorant.formal_geometric_truncation
#print axioms SiegelMajorant.formal_geometric_truncation_coeff
#print axioms SiegelMajorant.formal_one_sub_inverse_step
#print axioms SiegelMajorant.formal_inverse_geometric_coeff
#print axioms SiegelMajorant.formal_nonlinear_geometric_coeff
