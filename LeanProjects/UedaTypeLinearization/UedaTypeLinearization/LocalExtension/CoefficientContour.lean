module

public import UedaTypeLinearization.LocalExtension.CoefficientHermiteKernel
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Fixed-contour polynomial from coefficients, with comparison to Round5

Round6 / UNCOMPILED at delivery.

The operator is defined by coefficient-wise circle integrals. It uses no
factorization or selected roots. Its evaluation equals the Hermite integral
with the coefficient kernel. When a factorization is supplied only for
comparison, it equals the existing Round5 `hermitePolynomial`, including
repeated roots. This transfers the verified fixed-radius bound.

Not proved here: Cauchy division, agreement with an ambient function on a
curve, analytic parameter dependence AFTER integration, Stein extension,
or the original Theorems 1.1/1.2. These conclusions are not assumed either.
-/

@[expose] public section

open Set Metric Polynomial
open scoped BigOperators

namespace Ueda.Extension

noncomputable section

/-- The j-th coefficient obtained by integrating the root-free kernel. -/
def coefficientContourCoefficient {B : Type*} (c : B → ℕ → ℂ) (κ : ℕ)
    (x : B) (ρ : ℝ) (f : ℂ → ℂ) (j : ℕ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    ∮ t in C(0, ρ),
      f t * (coefficientHermiteKernel c (κ + 1) x t).coeff j /
        (coefficientPolynomial c (κ + 1) x).eval t

/-- A genuine polynomial defined directly from the coefficient list. -/
def coefficientContourPolynomial {B : Type*} (c : B → ℕ → ℂ) (κ : ℕ)
    (x : B) (ρ : ℝ) (f : ℂ → ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range κ, coefficientContourCoefficient c κ x ρ f j • X ^ j

theorem coefficientContourPolynomial_degree_lt {B : Type*} (c : B → ℕ → ℂ)
    (κ : ℕ) (x : B) (ρ : ℝ) (f : ℂ → ℂ) :
    (coefficientContourPolynomial c κ x ρ f).degree < (κ : WithBot ℕ) := by
  unfold coefficientContourPolynomial
  apply (Polynomial.degree_sum_le _ _).trans_lt
  apply (Finset.sup_lt_iff (WithBot.bot_lt_coe κ)).mpr
  intro j hj
  exact (Polynomial.degree_smul_le _ _).trans_lt (by
    rw [Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj))

private theorem polynomial_eval_eq_sum_of_degree_lt (p : ℂ[X]) (κ : ℕ)
    (hdeg : p.degree < (κ : WithBot ℕ)) (z : ℂ) :
    p.eval z = ∑ j ∈ Finset.range κ, p.coeff j * z ^ j := by
  by_cases hzero : p = 0
  · simp [hzero]
  · exact Polynomial.eval_eq_sum_range'
      ((Polynomial.natDegree_lt_iff_degree_lt hzero).mpr hdeg) z

/-- All integrability conditions are derived from continuity and the
nonvanishing of P on the fixed circle; individual roots are not used. -/
theorem coefficientContourCoefficient_circleIntegrable {B : Type*}
    (c : B → ℕ → ℂ) (κ : ℕ) (x : B) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (f : ℂ → ℂ) (hf : ContinuousOn f (sphere 0 ρ))
    (hP : ∀ t ∈ sphere (0 : ℂ) ρ, (coefficientPolynomial c (κ + 1) x).eval t ≠ 0)
    (j : ℕ) :
    CircleIntegrable (fun t =>
      f t * (coefficientHermiteKernel c (κ + 1) x t).coeff j /
        (coefficientPolynomial c (κ + 1) x).eval t) 0 ρ := by
  apply ContinuousOn.circleIntegrable hρ
  exact (hf.mul (continuous_coefficientHermiteKernel_coeff c (κ + 1) x j).continuousOn).div
    (coefficientPolynomial c (κ + 1) x).continuous.continuousOn hP

/-- Finite coefficient integration agrees with the normalized Hermite
integral. The kernel is a polynomial, so t=z causes no undefined quotient. -/
theorem coefficientContourPolynomial_eval_eq_integral {B : Type*}
    (c : B → ℕ → ℂ) (κ : ℕ) (x : B) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (f : ℂ → ℂ) (hf : ContinuousOn f (sphere 0 ρ))
    (hP : ∀ t ∈ sphere (0 : ℂ) ρ, (coefficientPolynomial c (κ + 1) x).eval t ≠ 0)
    (z : ℂ) :
    (coefficientContourPolynomial c κ x ρ f).eval z =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ∮ t in C(0, ρ), f t * (coefficientHermiteKernel c (κ + 1) x t).eval z /
          (coefficientPolynomial c (κ + 1) x).eval t := by
  have hexp (t : ℂ) : (coefficientHermiteKernel c (κ + 1) x t).eval z =
      ∑ j ∈ Finset.range κ, (coefficientHermiteKernel c (κ + 1) x t).coeff j * z ^ j :=
    polynomial_eval_eq_sum_of_degree_lt _ κ (coefficientHermiteKernel_degree_lt c κ x t) z
  have hci : ∀ j ∈ Finset.range κ, CircleIntegrable
      (fun t => z ^ j * (f t * (coefficientHermiteKernel c (κ + 1) x t).coeff j /
        (coefficientPolynomial c (κ + 1) x).eval t)) 0 ρ := by
    intro j _
    apply ContinuousOn.circleIntegrable hρ
    exact continuousOn_const.mul
      ((hf.mul (continuous_coefficientHermiteKernel_coeff c (κ + 1) x j).continuousOn).div
        (coefficientPolynomial c (κ + 1) x).continuous.continuousOn hP)
  have hformula :
      (∮ t in C(0, ρ), f t * (coefficientHermiteKernel c (κ + 1) x t).eval z /
        (coefficientPolynomial c (κ + 1) x).eval t) =
      ∑ j ∈ Finset.range κ, z ^ j * ∮ t in C(0, ρ),
        f t * (coefficientHermiteKernel c (κ + 1) x t).coeff j /
          (coefficientPolynomial c (κ + 1) x).eval t := by
    calc
      _ = ∮ t in C(0, ρ), ∑ j ∈ Finset.range κ, z ^ j *
          (f t * (coefficientHermiteKernel c (κ + 1) x t).coeff j /
            (coefficientPolynomial c (κ + 1) x).eval t) := by
        apply circleIntegral.integral_congr hρ
        intro t _
        change f t * (coefficientHermiteKernel c (κ + 1) x t).eval z /
            (coefficientPolynomial c (κ + 1) x).eval t = _
        rw [hexp, Finset.mul_sum, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [circleIntegral.integral_fun_sum hci]
        simp only [circleIntegral.integral_const_mul]
  rw [hformula, coefficientContourPolynomial, Polynomial.eval_finsetSum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X,
    coefficientContourCoefficient, smul_eq_mul]
  ring

/-- Independence of finite coefficient presentation, even after adding leading
zeros. The circle and input function are fixed; no roots are selected. -/
theorem coefficientContourPolynomial_eq_of_polynomial_eq {B D : Type*}
    (c : B → ℕ → ℂ) (d : D → ℕ → ℂ) (κ ell : ℕ) (x : B) (w : D)
    (hP : coefficientPolynomial c (κ + 1) x = coefficientPolynomial d (ell + 1) w)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (f : ℂ → ℂ) (hf : ContinuousOn f (sphere 0 ρ))
    (hzero : ∀ t ∈ sphere (0 : ℂ) ρ, (coefficientPolynomial c (κ + 1) x).eval t ≠ 0) :
    coefficientContourPolynomial c κ x ρ f = coefficientContourPolynomial d ell w ρ f := by
  have hzero' : ∀ t ∈ sphere (0 : ℂ) ρ,
      (coefficientPolynomial d (ell + 1) w).eval t ≠ 0 := by
    intro t ht
    rw [← hP]
    exact hzero t ht
  apply Polynomial.funext
  intro z
  rw [coefficientContourPolynomial_eval_eq_integral c κ x ρ hρ f hf hzero z,
    coefficientContourPolynomial_eval_eq_integral d ell w ρ hρ f hf hzero' z]
  apply congrArg (fun v : ℂ => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • v)
  apply circleIntegral.integral_congr hρ
  intro t _
  change f t * (coefficientHermiteKernel c (κ + 1) x t).eval z /
      (coefficientPolynomial c (κ + 1) x).eval t =
    f t * (coefficientHermiteKernel d (ell + 1) w t).eval z /
      (coefficientPolynomial d (ell + 1) w).eval t
  rw [coefficientHermiteKernel_eq_of_polynomial_eq c d (κ + 1) (ell + 1) x w hP t, hP]

/-- Fixed-circle additivity, with integrability proved rather than assumed. -/
theorem coefficientContourCoefficient_add {B : Type*} (c : B → ℕ → ℂ)
    (κ : ℕ) (x : B) (ρ : ℝ) (hρ : 0 ≤ ρ) (f g : ℂ → ℂ)
    (hf : ContinuousOn f (sphere 0 ρ)) (hg : ContinuousOn g (sphere 0 ρ))
    (hP : ∀ t ∈ sphere (0 : ℂ) ρ, (coefficientPolynomial c (κ + 1) x).eval t ≠ 0)
    (j : ℕ) :
    coefficientContourCoefficient c κ x ρ (fun t => f t + g t) j =
      coefficientContourCoefficient c κ x ρ f j + coefficientContourCoefficient c κ x ρ g j := by
  simp only [coefficientContourCoefficient, add_mul, add_div]
  rw [circleIntegral.integral_add
    (coefficientContourCoefficient_circleIntegrable c κ x ρ hρ f hf hP j)
    (coefficientContourCoefficient_circleIntegrable c κ x ρ hρ g hg hP j), smul_add]

theorem coefficientContourCoefficient_const_mul {B : Type*} (c : B → ℕ → ℂ)
    (κ : ℕ) (x : B) (ρ : ℝ) (f : ℂ → ℂ) (a : ℂ) (j : ℕ) :
    coefficientContourCoefficient c κ x ρ (fun t => a * f t) j =
      a * coefficientContourCoefficient c κ x ρ f j := by
  simp only [coefficientContourCoefficient, mul_assoc, mul_div_assoc,
    circleIntegral.integral_const_mul, smul_eq_mul]
  ring

theorem coefficientContourPolynomial_add {B : Type*} (c : B → ℕ → ℂ)
    (κ : ℕ) (x : B) (ρ : ℝ) (hρ : 0 ≤ ρ) (f g : ℂ → ℂ)
    (hf : ContinuousOn f (sphere 0 ρ)) (hg : ContinuousOn g (sphere 0 ρ))
    (hP : ∀ t ∈ sphere (0 : ℂ) ρ, (coefficientPolynomial c (κ + 1) x).eval t ≠ 0) :
    coefficientContourPolynomial c κ x ρ (fun t => f t + g t) =
      coefficientContourPolynomial c κ x ρ f + coefficientContourPolynomial c κ x ρ g := by
  unfold coefficientContourPolynomial
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [coefficientContourCoefficient_add c κ x ρ hρ f g hf hg hP j, add_smul]

theorem coefficientContourPolynomial_const_mul {B : Type*} (c : B → ℕ → ℂ)
    (κ : ℕ) (x : B) (ρ : ℝ) (f : ℂ → ℂ) (a : ℂ) :
    coefficientContourPolynomial c κ x ρ (fun t => a * f t) =
      a • coefficientContourPolynomial c κ x ρ f := by
  simp only [coefficientContourPolynomial, coefficientContourCoefficient_const_mul,
    Finset.smul_sum, mul_smul]

/-- Comparison to Round5. Root data appears only in the comparison hypothesis;
the polynomial on the left was constructed without it. Repeated roots are allowed. -/
theorem coefficientContourPolynomial_eq_hermitePolynomial {B : Type*}
    (c : B → ℕ → ℂ) (κ : ℕ) (x : B) (a : ℕ → ℂ)
    (hP : coefficientPolynomial c (κ + 1) x = nodePolynomial a κ)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (f : ℂ → ℂ) (hf : ContinuousOn f (sphere 0 ρ))
    (ha : ∀ t ∈ sphere (0 : ℂ) ρ, ∀ j < κ, t ≠ a j) :
    coefficientContourPolynomial c κ x ρ f = hermitePolynomial a κ ρ f := by
  have hzero : ∀ t ∈ sphere (0 : ℂ) ρ,
      (coefficientPolynomial c (κ + 1) x).eval t ≠ 0 := by
    intro t ht
    rw [hP]
    exact nodePolynomial_eval_ne_zero a κ t (ha t ht)
  apply Polynomial.funext
  intro z
  rw [coefficientContourPolynomial_eval_eq_integral c κ x ρ hρ f hf hzero z,
    hermitePolynomial_eval_eq_integral a κ ρ hρ f hf ha z]
  apply congrArg (fun w : ℂ => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • w)
  apply circleIntegral.integral_congr hρ
  intro t _
  change f t * (coefficientHermiteKernel c (κ + 1) x t).eval z /
      (coefficientPolynomial c (κ + 1) x).eval t =
    f t * normalizedHermiteKernel a κ t z
  rw [coefficientHermiteKernel_eq_hermiteKernelPolynomial c (κ + 1) x a κ hP t, hP]
  simp only [normalizedHermiteKernel, mul_div_assoc]

/-- The verified fixed-radius Hermite bound transfers to the coefficient
construction. This is not the radius-to-one limiting estimate. -/
theorem norm_coefficientContourPolynomial_eval_le {B : Type*}
    (c : B → ℕ → ℂ) (κ : ℕ) (x : B) (a : ℕ → ℂ)
    (hP : coefficientPolynomial c (κ + 1) x = nodePolynomial a κ)
    (ρ θ b M : ℝ) (hθ : 0 ≤ θ) (hθρ : θ < ρ) (hM : 0 ≤ M)
    (ha : ∀ j < κ, ‖a j‖ ≤ θ) (f : ℂ → ℂ)
    (hfc : ContinuousOn f (sphere 0 ρ))
    (hf : ∀ t, ‖t‖ = ρ → ‖f t‖ ≤ M) (z : ℂ) (hz : ‖z‖ ≤ b) :
    ‖(coefficientContourPolynomial c κ x ρ f).eval z‖ ≤
      (∑ j ∈ Finset.range κ, ρ * (b + θ) ^ j / (ρ - θ) ^ (j + 1)) * M := by
  have hρ : 0 ≤ ρ := (hθ.trans_lt hθρ).le
  have havoid : ∀ t ∈ sphere (0 : ℂ) ρ, ∀ j < κ, t ≠ a j := by
    intro t ht j hj heq
    have htρ : ‖t‖ = ρ := by simpa only [mem_sphere, dist_zero_right] using ht
    have hnode := ha j hj
    rw [← heq, htρ] at hnode
    exact (not_le_of_gt hθρ) hnode
  rw [coefficientContourPolynomial_eq_hermitePolynomial c κ x a hP ρ hρ f hfc havoid]
  exact norm_hermitePolynomial_eval_le a κ ρ θ b M hθ hθρ hM ha f hf z hz

end
end Ueda.Extension
