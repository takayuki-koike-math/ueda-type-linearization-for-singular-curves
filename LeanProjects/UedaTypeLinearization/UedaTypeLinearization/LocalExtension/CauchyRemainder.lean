module

public import UedaTypeLinearization.LocalExtension.CoefficientContour
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Cauchy division for the existing coefficient-contour polynomial

Round8. New code: not compiled in the authoring environment.

No new background assumption is used in this module. The contour polynomial is
exactly the Round6 definition. Cauchy's formula, integrability on the circle,
and the polynomial kernel identity give f - R = P * q on the inner disk.
The quotient q is analytic there, including at repeated roots of P. No roots
are numbered and no separability assumption is made.
-/

@[expose] public section

open Set Metric Polynomial
open scoped Topology

namespace Ueda.Extension

noncomputable section

/-- The quotient is an integral of f/P on the boundary, NOT division by P(y).
It is thus defined at the zeros of P inside the circle. -/
def coefficientCauchyQuotient {B : Type*} (c : B → ℕ → ℂ) (κ : ℕ)
    (x : B) (ρ : ℝ) (f : ℂ → ℂ) (y : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    ∮ t in C(0, ρ), (t - y)⁻¹ •
      (f t / (coefficientPolynomial c (κ + 1) x).eval t)

/-- An interior point is never a boundary point. -/
theorem circle_sub_ne_zero_of_mem_ball {ρ : ℝ} {y t : ℂ}
    (hy : y ∈ ball 0 ρ) (ht : t ∈ sphere 0 ρ) : t - y ≠ 0 := by
  apply sub_ne_zero.mpr
  intro heq
  have ht' : ‖t‖ = ρ := by simpa only [mem_sphere, dist_zero_right] using ht
  have hy' : ‖y‖ < ρ := by simpa only [mem_ball, dist_zero_right] using hy
  rw [heq] at ht'
  exact (ne_of_lt hy') ht'

/-- Continuity in the contour variable follows from the finite algebraic
formula, without introducing a topology on the parameter type B. -/
theorem continuous_coefficientHermiteKernel_eval_fixed {B : Type*}
    (c : B → ℕ → ℂ) (n : ℕ) (x : B) (y : ℂ) :
    Continuous (fun t : ℂ => (coefficientHermiteKernel c n x t).eval y) := by
  simp only [coefficientHermiteKernel_eval]
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hd : Continuous (fun t : ℂ => powerDifference n t y) :=
      (continuous_powerDifference n).comp (continuous_id.prodMk continuous_const)
    exact ih.add (continuous_const.mul hd)

/-- Algebraic splitting on the integration circle. -/
theorem coefficientHermite_integrand_split {B : Type*}
    (c : B → ℕ → ℂ) (κ : ℕ) (x : B) (f : ℂ → ℂ) (t y : ℂ)
    (hty : t - y ≠ 0)
    (hPt : (coefficientPolynomial c (κ + 1) x).eval t ≠ 0) :
    f t / (t - y) -
        f t * (coefficientHermiteKernel c (κ + 1) x t).eval y /
          (coefficientPolynomial c (κ + 1) x).eval t =
      (coefficientPolynomial c (κ + 1) x).eval y *
        ((t - y)⁻¹ * (f t / (coefficientPolynomial c (κ + 1) x).eval t)) := by
  have hk := coefficientHermiteKernel_identity c (κ + 1) x t y
  have hdiv : (coefficientHermiteKernel c (κ + 1) x t).eval y =
      ((coefficientPolynomial c (κ + 1) x).eval t -
        (coefficientPolynomial c (κ + 1) x).eval y) / (t - y) := by
    apply (eq_div_iff hty).mpr
    simpa only [mul_comm] using hk
  rw [hdiv]
  field_simp [hty, hPt] <;> ring

/-- Cauchy's formula applied to the same contour polynomial used in Round6.
The identity is valid at EVERY interior y, not just away from the zeros of P. -/
theorem coefficientContourPolynomial_cauchy_division {B : Type*}
    (c : B → ℕ → ℂ) (κ : ℕ) (x : B) (ρ : ℝ) (hρ : 0 < ρ)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (closedBall 0 ρ))
    (hP : ∀ t ∈ sphere 0 ρ, (coefficientPolynomial c (κ + 1) x).eval t ≠ 0)
    (y : ℂ) (hy : y ∈ ball 0 ρ) :
    f y - (coefficientContourPolynomial c κ x ρ f).eval y =
      (coefficientPolynomial c (κ + 1) x).eval y *
        coefficientCauchyQuotient c κ x ρ f y := by
  have hfc : ContinuousOn f (sphere 0 ρ) :=
    hf.continuousOn.mono sphere_subset_closedBall
  have hdiff : ∀ t ∈ sphere (0 : ℂ) ρ, t - y ≠ 0 :=
    fun t ht => circle_sub_ne_zero_of_mem_ball hy ht
  have ha : CircleIntegrable (fun t => f t / (t - y)) 0 ρ :=
    (hfc.div (continuousOn_id.sub continuousOn_const) hdiff).circleIntegrable hρ.le
  have hb : CircleIntegrable
      (fun t => f t * (coefficientHermiteKernel c (κ + 1) x t).eval y /
        (coefficientPolynomial c (κ + 1) x).eval t) 0 ρ :=
    ((hfc.mul (continuous_coefficientHermiteKernel_eval_fixed c (κ + 1) x y).continuousOn).div
      (coefficientPolynomial c (κ + 1) x).continuous.continuousOn hP).circleIntegrable hρ.le
  have hcauchy : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      (∮ t in C(0, ρ), f t / (t - y)) = f y := by
    simpa only [smul_eq_mul, div_eq_inv_mul] using
      (Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        (f := f) (s := (∅ : Set ℂ)) countable_empty hy hf.continuousOn
        (fun t ht => (hf t (ball_subset_closedBall ht.1)).differentiableAt))
  have hsplit :
      (∮ t in C(0, ρ), f t / (t - y) -
        f t * (coefficientHermiteKernel c (κ + 1) x t).eval y /
          (coefficientPolynomial c (κ + 1) x).eval t) =
      (∮ t in C(0, ρ), (coefficientPolynomial c (κ + 1) x).eval y *
        ((t - y)⁻¹ * (f t / (coefficientPolynomial c (κ + 1) x).eval t))) := by
    apply circleIntegral.integral_congr hρ.le
    intro t ht
    exact coefficientHermite_integrand_split c κ x f t y (hdiff t ht) (hP t ht)
  calc
    _ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        (∮ t in C(0, ρ), f t / (t - y)) -
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        (∮ t in C(0, ρ), f t * (coefficientHermiteKernel c (κ + 1) x t).eval y /
          (coefficientPolynomial c (κ + 1) x).eval t) := by
      rw [hcauchy, coefficientContourPolynomial_eval_eq_integral c κ x ρ hρ.le f hfc hP y]
    _ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        (∮ t in C(0, ρ), f t / (t - y) -
          f t * (coefficientHermiteKernel c (κ + 1) x t).eval y /
            (coefficientPolynomial c (κ + 1) x).eval t) := by
      rw [circleIntegral.integral_sub ha hb, smul_sub]
    _ = _ := by
      rw [hsplit, circleIntegral.integral_const_mul]
      simp only [coefficientCauchyQuotient, smul_eq_mul]
      ring

/-- At any zero inside the circle the actual remainder agrees with f.
Repeated roots are allowed; no reducedness or simplicity is needed here. -/
theorem coefficientContourPolynomial_eval_eq_of_root {B : Type*}
    (c : B → ℕ → ℂ) (κ : ℕ) (x : B) (ρ : ℝ) (hρ : 0 < ρ)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (closedBall 0 ρ))
    (hP : ∀ t ∈ sphere 0 ρ, (coefficientPolynomial c (κ + 1) x).eval t ≠ 0)
    (y : ℂ) (hy : y ∈ ball 0 ρ)
    (hroot : (coefficientPolynomial c (κ + 1) x).eval y = 0) :
    (coefficientContourPolynomial c κ x ρ f).eval y = f y := by
  have h := coefficientContourPolynomial_cauchy_division c κ x ρ hρ f hf hP y hy
  rw [hroot, zero_mul] at h
  exact (sub_eq_zero.mp h).symm

/-- The quotient integral is analytic throughout the interior, even at the
zeros of P. Boundary continuity suffices for this regularity statement. -/
theorem analyticOnNhd_coefficientCauchyQuotient {B : Type*}
    (c : B → ℕ → ℂ) (κ : ℕ) (x : B) (ρ : ℝ) (hρ : 0 < ρ)
    (f : ℂ → ℂ) (hf : ContinuousOn f (sphere 0 ρ))
    (hP : ∀ t ∈ sphere 0 ρ, (coefficientPolynomial c (κ + 1) x).eval t ≠ 0) :
    AnalyticOnNhd ℂ (coefficientCauchyQuotient c κ x ρ f) (ball 0 ρ) := by
  have hci : CircleIntegrable
      (fun t => f t / (coefficientPolynomial c (κ + 1) x).eval t) 0 ρ :=
    (hf.div (coefficientPolynomial c (κ + 1) x).continuous.continuousOn hP).circleIntegrable hρ.le
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro y hy
  have hy' : y ∉ sphere (0 : ℂ) |ρ| := by
    rw [abs_of_pos hρ]
    intro hs
    exact circle_sub_ne_zero_of_mem_ball hy hs (sub_self y)
  exact ((Complex.hasDerivAt_circleIntegral_sub_inv_smul hci hy').const_smul
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹)).differentiableAt.differentiableWithinAt

end
end Ueda.Extension
