module

public import UedaTypeLinearization.LocalExtension.HermiteKernel
public import UedaTypeLinearization.LocalExtension.UniformRootSeparation
public import Mathlib.Analysis.Analytic.Constructions

/-!
# The Hermite kernel constructed from coefficients, without choosing roots

Round6 / UNCOMPILED at delivery. The Round5 sources are unchanged.

This file constructs the polynomial in `z` satisfying
`(t-z) H(t,z) = P(t)-P(z)` directly from the finite coefficient family used by
`coefficientPolynomial`. The diagonal value, degree bound, presentation
independence, and agreement with the existing node kernel are proved below.
Repeated roots and a vanishing leading coefficient are allowed.

Analyticity below is for the coefficients of the KERNEL before integration.
It is not an assertion of analytic parameter dependence of its contour integral
and does not supply the remaining `hremainder` input of Lemma 4.3.
-/

@[expose] public section

open Set Polynomial
open scoped BigOperators

namespace Ueda.Extension

noncomputable section

/-- The polynomial `(t^n-z^n)/(t-z)`, defined without division. -/
def powerDifferencePolynomial : ℕ → ℂ → ℂ[X]
  | 0, _ => 0
  | n + 1, t => t • powerDifferencePolynomial n t + X ^ n

@[simp] theorem powerDifferencePolynomial_eval (n : ℕ) (t z : ℂ) :
    (powerDifferencePolynomial n t).eval z = powerDifference n t z := by
  induction n with
  | zero => simp [powerDifferencePolynomial, powerDifference]
  | succ n ih =>
    simp only [powerDifferencePolynomial, Polynomial.eval_add, Polynomial.eval_smul,
      Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul, ih, powerDifference]
    calc
      t * powerDifference n t z + z ^ n =
          (t - z) * powerDifference n t z + z * powerDifference n t z + z ^ n := by ring
      _ = t ^ n + z * powerDifference n t z := by
        rw [sub_mul_powerDifference]
        ring

/-- The strict degree bound also covers the zero polynomial and n=0. -/
theorem powerDifferencePolynomial_degree_lt (n : ℕ) (t : ℂ) :
    (powerDifferencePolynomial n t).degree < (n : WithBot ℕ) := by
  induction n with
  | zero => simp [powerDifferencePolynomial]
  | succ n ih =>
    have hn : (n : WithBot ℕ) < ((n + 1 : ℕ) : WithBot ℕ) :=
      WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt
      ((Polynomial.degree_smul_le _ _).trans_lt (ih.trans hn))
      (by simpa only [Polynomial.degree_X_pow] using hn))

/-- `n` is the length of the coefficient list, not the degree of P.
For a polynomial of degree kappa use n=kappa+1. -/
def coefficientHermiteKernel {B : Type*} (c : B → ℕ → ℂ) : ℕ → B → ℂ → ℂ[X]
  | 0, _, _ => 0
  | n + 1, x, t => coefficientHermiteKernel c n x t + c x n • powerDifferencePolynomial n t

@[simp] theorem coefficientHermiteKernel_eval {B : Type*} (c : B → ℕ → ℂ)
    (n : ℕ) (x : B) (t z : ℂ) :
    (coefficientHermiteKernel c n x t).eval z = coefficientDifference c n x t z := by
  induction n with
  | zero => simp [coefficientHermiteKernel, coefficientDifference]
  | succ n ih =>
    simp only [coefficientHermiteKernel, coefficientDifference, Polynomial.eval_add,
      Polynomial.eval_smul, smul_eq_mul, powerDifferencePolynomial_eval, ih]

/-- Exact identity including the diagonal; no nonvanishing hypothesis. -/
theorem coefficientHermiteKernel_identity {B : Type*} (c : B → ℕ → ℂ)
    (n : ℕ) (x : B) (t z : ℂ) :
    (t - z) * (coefficientHermiteKernel c n x t).eval z =
      (coefficientPolynomial c n x).eval t - (coefficientPolynomial c n x).eval z := by
  rw [coefficientHermiteKernel_eval]
  exact coefficientDifference_identity c n x t z

/-- The identity is an equality of polynomials, not just away from the diagonal. -/
theorem coefficientHermiteKernel_polynomial_identity {B : Type*} (c : B → ℕ → ℂ)
    (n : ℕ) (x : B) (t : ℂ) :
    (C t - X) * coefficientHermiteKernel c n x t =
      C ((coefficientPolynomial c n x).eval t) - coefficientPolynomial c n x := by
  apply Polynomial.funext
  intro z
  simpa only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X] using coefficientHermiteKernel_identity c n x t z

/-- At a repeated root the kernel still has its correct diagonal value. -/
theorem coefficientHermiteKernel_diagonal {B : Type*} (c : B → ℕ → ℂ)
    (n : ℕ) (x : B) (t : ℂ) :
    (coefficientHermiteKernel c n x t).eval t =
      (coefficientPolynomial c n x).derivative.eval t := by
  rw [coefficientHermiteKernel_eval]
  exact coefficientDifference_diagonal c n x t

/-- A list of kappa+1 coefficients yields a kernel of degree < kappa.
The constant case kappa=0 is included. -/
theorem coefficientHermiteKernel_degree_lt {B : Type*} (c : B → ℕ → ℂ)
    (κ : ℕ) (x : B) (t : ℂ) :
    (coefficientHermiteKernel c (κ + 1) x t).degree < (κ : WithBot ℕ) := by
  induction κ with
  | zero => simp [coefficientHermiteKernel, powerDifferencePolynomial]
  | succ κ ih =>
    have hn : (κ : WithBot ℕ) < ((κ + 1 : ℕ) : WithBot ℕ) :=
      WithBot.coe_lt_coe.mpr (Nat.lt_succ_self κ)
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt (ih.trans hn)
      ((Polynomial.degree_smul_le _ _).trans_lt
        (powerDifferencePolynomial_degree_lt (κ + 1) t)))

private theorem constant_sub_X_ne_zero (t : ℂ) : (C t - X : ℂ[X]) ≠ 0 := by
  intro h
  have h1 := congrArg (fun p : ℂ[X] => p.coeff 1) h
  norm_num at h1

/-- Two coefficient presentations of the same polynomial give exactly the
same kernel, even when their list lengths differ. -/
theorem coefficientHermiteKernel_eq_of_polynomial_eq {B D : Type*}
    (c : B → ℕ → ℂ) (d : D → ℕ → ℂ) (n m : ℕ) (x : B) (w : D)
    (hP : coefficientPolynomial c n x = coefficientPolynomial d m w) (t : ℂ) :
    coefficientHermiteKernel c n x t = coefficientHermiteKernel d m w t := by
  apply mul_left_cancel₀ (constant_sub_X_ne_zero t)
  rw [coefficientHermiteKernel_polynomial_identity,
    coefficientHermiteKernel_polynomial_identity, hP]

/-- Polynomial form of the identity of the existing Round5 node kernel. -/
theorem hermiteKernelPolynomial_polynomial_identity (a : ℕ → ℂ) (κ : ℕ) (t : ℂ) :
    (C t - X) * hermiteKernelPolynomial a κ t =
      C ((nodePolynomial a κ).eval t) - nodePolynomial a κ := by
  apply Polynomial.funext
  intro z
  simpa only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X] using hermiteKernelPolynomial_identity a κ t z

/-- Comparison with the verified Round5 construction. A factorization is used
only for comparison, not in the definition of the coefficient kernel. -/
theorem coefficientHermiteKernel_eq_hermiteKernelPolynomial {B : Type*}
    (c : B → ℕ → ℂ) (n : ℕ) (x : B) (a : ℕ → ℂ) (κ : ℕ)
    (hP : coefficientPolynomial c n x = nodePolynomial a κ) (t : ℂ) :
    coefficientHermiteKernel c n x t = hermiteKernelPolynomial a κ t := by
  apply mul_left_cancel₀ (constant_sub_X_ne_zero t)
  rw [coefficientHermiteKernel_polynomial_identity,
    hermiteKernelPolynomial_polynomial_identity, hP]

/-- This uniqueness argument shows that reordering roots changes no kernel. -/
theorem hermiteKernelPolynomial_eq_of_nodePolynomial_eq (a b : ℕ → ℂ) (n m : ℕ)
    (hP : nodePolynomial a n = nodePolynomial b m) (t : ℂ) :
    hermiteKernelPolynomial a n t = hermiteKernelPolynomial b m t := by
  apply mul_left_cancel₀ (constant_sub_X_ne_zero t)
  rw [hermiteKernelPolynomial_polynomial_identity,
    hermiteKernelPolynomial_polynomial_identity, hP]

/-- Continuity in the integration variable; no root separation is used. -/
@[fun_prop] theorem continuous_powerDifferencePolynomial_coeff (n j : ℕ) :
    Continuous (fun t : ℂ => (powerDifferencePolynomial n t).coeff j) := by
  induction n with
  | zero => simpa only [powerDifferencePolynomial, Polynomial.coeff_zero] using
      (continuous_const : Continuous (fun _ : ℂ => (0 : ℂ)))
  | succ n ih =>
    simpa only [powerDifferencePolynomial, Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul, Pi.add_def, Pi.mul_def, id_def] using
      (continuous_id.mul ih).add
        (continuous_const : Continuous (fun _ : ℂ => (X ^ n : ℂ[X]).coeff j))

@[fun_prop] theorem continuous_coefficientHermiteKernel_coeff {B : Type*}
    (c : B → ℕ → ℂ) (n : ℕ) (x : B) (j : ℕ) :
    Continuous (fun t : ℂ => (coefficientHermiteKernel c n x t).coeff j) := by
  induction n with
  | zero => simpa only [coefficientHermiteKernel, Polynomial.coeff_zero] using
      (continuous_const : Continuous (fun _ : ℂ => (0 : ℂ)))
  | succ n ih =>
    simpa only [coefficientHermiteKernel, Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul, Pi.add_def, Pi.mul_def] using
      ih.add ((continuous_const : Continuous (fun _ : ℂ => c x n)).mul
        (continuous_powerDifferencePolynomial_coeff n j))

section AnalyticParameters

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Analyticity is stable under analytic parameter substitutions for t. -/
theorem analyticOnNhd_powerDifferencePolynomial_coeff {U : Set E} {t : E → ℂ}
    (ht : AnalyticOnNhd ℂ t U) (n j : ℕ) :
    AnalyticOnNhd ℂ (fun x => (powerDifferencePolynomial n (t x)).coeff j) U := by
  induction n with
  | zero => simpa only [powerDifferencePolynomial, Polynomial.coeff_zero] using
      (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  | succ n ih =>
    simpa only [powerDifferencePolynomial, Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul, Pi.add_def, Pi.mul_def] using
      (ht.mul ih).add (analyticOnNhd_const :
        AnalyticOnNhd ℂ (fun _ : E => (X ^ n : ℂ[X]).coeff j) U)

/-- The coefficients of the kernel vary analytically with all analytic input
parameters, including through collisions of roots. No roots occur in the input. -/
theorem analyticOnNhd_coefficientHermiteKernel_coeff {U : Set E}
    (c : E → ℕ → ℂ) {t : E → ℂ} (ht : AnalyticOnNhd ℂ t U) (n : ℕ)
    (hc : ∀ i < n, AnalyticOnNhd ℂ (fun x => c x i) U) (j : ℕ) :
    AnalyticOnNhd ℂ (fun x => (coefficientHermiteKernel c n x (t x)).coeff j) U := by
  revert hc
  induction n with
  | zero =>
    intro _
    simpa only [coefficientHermiteKernel, Polynomial.coeff_zero] using
      (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  | succ n ih =>
    intro hc
    have hc' : ∀ i < n, AnalyticOnNhd ℂ (fun x => c x i) U :=
      fun i hi => hc i (Nat.lt_trans hi (Nat.lt_succ_self n))
    simpa only [coefficientHermiteKernel, Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul, Pi.add_def, Pi.mul_def] using
      (ih hc').add ((hc n (Nat.lt_succ_self n)).mul
        (analyticOnNhd_powerDifferencePolynomial_coeff ht n j))

end AnalyticParameters

end
end Ueda.Extension
