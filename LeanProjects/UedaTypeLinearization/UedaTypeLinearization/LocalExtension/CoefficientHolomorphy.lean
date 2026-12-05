module

public import UedaTypeLinearization.LocalExtension.ParametricCircle
public import UedaTypeLinearization.LocalExtension.CoefficientContour
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Analyticity AFTER the coefficient contour integrals

Round7 / UNCOMPILED at first delivery. All Round6 files are unchanged.

The coefficient contour integral is the actual Round6 definition. Its parameter
analyticity is derived from analytic polynomial coefficients, joint analyticity
of the ambient representative near the fixed circle, and nonvanishing of the
polynomial on that circle. There are no assumptions on roots, their separation,
or a numbering of roots. The resulting polynomial is jointly analytic in (x,y).

This file supplies the regularity part of the proposed remainder construction.
It does NOT establish equality with the original function on the curve, Cauchy
divisibility, or existence of an ambient representative of a structure-sheaf
function. Consequently it does not yet discharge `hremainder` in full.
-/

@[expose] public section

open Set Metric Polynomial
open scoped BigOperators Topology ContDiff Manifold

namespace Ueda.Extension

noncomputable section

/-- Substitution of the parameter commutes with the finite coefficient sum. -/
@[simp] theorem coefficientPolynomial_comp_parameter {B D : Type*}
    (c : B → ℕ → ℂ) (g : D → B) (n : ℕ) (x : D) :
    coefficientPolynomial (fun z i => c (g z) i) n x =
      coefficientPolynomial c n (g x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [coefficientPolynomial, ih]

/-- The same parameter substitution for the coefficient-defined Hermite kernel. -/
@[simp] theorem coefficientHermiteKernel_comp_parameter {B D : Type*}
    (c : B → ℕ → ℂ) (g : D → B) (n : ℕ) (x : D) (t : ℂ) :
    coefficientHermiteKernel (fun z i => c (g z) i) n x t =
      coefficientHermiteKernel c n (g x) t := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [coefficientHermiteKernel, ih]

section PolynomialParameters

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Joint analytic evaluation of the coefficient polynomial; this is an
algebraic input to division, not an analyticity assertion about an integral. -/
theorem analyticOnNhd_coefficientPolynomial_eval_substitution {U : Set E}
    (c : E → ℕ → ℂ) {t : E → ℂ} (ht : AnalyticOnNhd ℂ t U)
    (n : ℕ) (hc : ∀ i < n, AnalyticOnNhd ℂ (fun x => c x i) U) :
    AnalyticOnNhd ℂ (fun x => (coefficientPolynomial c n x).eval (t x)) U := by
  revert hc
  induction n with
  | zero =>
    intro _
    simpa only [coefficientPolynomial, Polynomial.eval_zero] using
      (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  | succ n ih =>
    intro hc
    have hc' : ∀ i < n, AnalyticOnNhd ℂ (fun x => c x i) U :=
      fun i hi => hc i (Nat.lt_trans hi (Nat.lt_succ_self n))
    simpa only [coefficientPolynomial, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Pi.add_def, Pi.mul_def, Pi.pow_def] using
      (ih hc').add ((hc n (Nat.lt_succ_self n)).mul (ht.pow n))

end PolynomialParameters

/-- The complete, divided integrand is jointly analytic near U x circle.
Nonvanishing is required only on that set, and analyticity supplies local
neighborhoods. No global positive lower bound is included as an extra input. -/
theorem analyticOnNhd_coefficientContourIntegrand
    {U : Set ℂ} (c : ℂ → ℕ → ℂ) (κ : ℕ)
    (hc : ∀ i < κ + 1, AnalyticOnNhd ℂ (fun x => c x i) U)
    (ρ : ℝ) (F : ℂ × ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (U ×ˢ sphere 0 ρ))
    (hP : ∀ x ∈ U, ∀ t ∈ sphere 0 ρ,
      (coefficientPolynomial c (κ + 1) x).eval t ≠ 0) (j : ℕ) :
    AnalyticOnNhd ℂ
      (fun z : ℂ × ℂ => F z * (coefficientHermiteKernel c (κ + 1) z.1 z.2).coeff j /
        (coefficientPolynomial c (κ + 1) z.1).eval z.2) (U ×ˢ sphere 0 ρ) := by
  let d : (ℂ × ℂ) → ℕ → ℂ := fun z i => c z.1 i
  have hd : ∀ i < κ + 1,
      AnalyticOnNhd ℂ (fun z : ℂ × ℂ => d z i) (U ×ˢ sphere 0 ρ) := by
    intro i hi
    exact (hc i hi).comp
      (analyticOnNhd_fst : AnalyticOnNhd ℂ (fun z : ℂ × ℂ => z.1) (U ×ˢ sphere 0 ρ))
      (fun z hz => hz.1)
  have hsnd : AnalyticOnNhd ℂ (fun z : ℂ × ℂ => z.2) (U ×ˢ sphere 0 ρ) :=
    analyticOnNhd_snd
  have hkernel : AnalyticOnNhd ℂ
      (fun z : ℂ × ℂ => (coefficientHermiteKernel c (κ + 1) z.1 z.2).coeff j)
      (U ×ˢ sphere 0 ρ) := by
    simpa only [d, coefficientHermiteKernel_comp_parameter] using
      analyticOnNhd_coefficientHermiteKernel_coeff d hsnd (κ + 1) hd j
  have hpoly : AnalyticOnNhd ℂ
      (fun z : ℂ × ℂ => (coefficientPolynomial c (κ + 1) z.1).eval z.2)
      (U ×ˢ sphere 0 ρ) := by
    simpa only [d, coefficientPolynomial_comp_parameter] using
      analyticOnNhd_coefficientPolynomial_eval_substitution d hsnd (κ + 1) hd
  exact (hF.mul hkernel).div hpoly (fun z hz => hP z.1 hz.1 z.2 hz.2)

/-- The actual contour coefficients are analytic in x AFTER integration.
The only analytic inputs concern the polynomial coefficients and the ambient
integrand before integration. The radius is fixed independently of x. -/
theorem analyticOnNhd_coefficientContourCoefficient
    {U : Set ℂ} (hU : IsOpen U) (c : ℂ → ℕ → ℂ) (κ : ℕ)
    (hc : ∀ i < κ + 1, AnalyticOnNhd ℂ (fun x => c x i) U)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (F : ℂ × ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (U ×ˢ sphere 0 ρ))
    (hP : ∀ x ∈ U, ∀ t ∈ sphere 0 ρ,
      (coefficientPolynomial c (κ + 1) x).eval t ≠ 0) (j : ℕ) :
    AnalyticOnNhd ℂ
      (fun x => coefficientContourCoefficient c κ x ρ (fun t => F (x, t)) j) U := by
  let f : ℂ → ℂ → ℂ := fun x t =>
    F (x, t) * (coefficientHermiteKernel c (κ + 1) x t).coeff j /
      (coefficientPolynomial c (κ + 1) x).eval t
  have hf : AnalyticOnNhd ℂ f.uncurry (U ×ˢ sphere 0 ρ) :=
    analyticOnNhd_coefficientContourIntegrand c κ hc ρ F hF hP j
  have hI := analyticOnNhd_circleIntegral_of_joint_analyticOnNhd hU f 0 ρ hρ hf
  simpa only [coefficientContourCoefficient, f] using
    ((analyticOnNhd_const : AnalyticOnNhd ℂ
      (fun _ : ℂ => (2 * (Real.pi : ℂ) * Complex.I)⁻¹) U).smul hI)

/-- The evaluated contour polynomial is jointly analytic in (x,y), on the
SAME open parameter set and all y. No restriction to |y| < rho is needed for
this regularity result; equality with the input function is a separate task. -/
theorem analyticOnNhd_coefficientContourPolynomial_joint
    {U : Set ℂ} (hU : IsOpen U) (c : ℂ → ℕ → ℂ) (κ : ℕ)
    (hc : ∀ i < κ + 1, AnalyticOnNhd ℂ (fun x => c x i) U)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (F : ℂ × ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (U ×ˢ sphere 0 ρ))
    (hP : ∀ x ∈ U, ∀ t ∈ sphere 0 ρ,
      (coefficientPolynomial c (κ + 1) x).eval t ≠ 0) :
    AnalyticOnNhd ℂ
      (fun z : ℂ × ℂ =>
        (coefficientContourPolynomial c κ z.1 ρ (fun t => F (z.1, t))).eval z.2)
      (U ×ˢ (univ : Set ℂ)) := by
  have hsnd : AnalyticOnNhd ℂ (fun z : ℂ × ℂ => z.2) (U ×ˢ (univ : Set ℂ)) :=
    analyticOnNhd_snd
  have hterm (j : ℕ) : AnalyticOnNhd ℂ
      (fun z : ℂ × ℂ =>
        coefficientContourCoefficient c κ z.1 ρ (fun t => F (z.1, t)) j * z.2 ^ j)
      (U ×ˢ (univ : Set ℂ)) := by
    have hj := analyticOnNhd_coefficientContourCoefficient hU c κ hc ρ hρ F hF hP j
    have hj' : AnalyticOnNhd ℂ
        (fun z : ℂ × ℂ => coefficientContourCoefficient c κ z.1 ρ (fun t => F (z.1, t)) j)
        (U ×ˢ (univ : Set ℂ)) :=
      hj.comp (analyticOnNhd_fst : AnalyticOnNhd ℂ (fun z : ℂ × ℂ => z.1)
        (U ×ˢ (univ : Set ℂ))) (fun z hz => hz.1)
    exact hj'.mul (hsnd.pow j)
  have hsum := (Finset.range κ).analyticOnNhd_fun_sum (fun j _ => hterm j)
  simpa only [coefficientContourPolynomial, Polynomial.eval_finsetSum,
    Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul] using hsum

/-- The exact `ContMDiffOn` regularity used by the older remainder bridge.
This supplies regularity, NOT the missing curve-restriction equality. -/
theorem contMDiffOn_coefficientContourPolynomial_joint
    {U : Set ℂ} (hU : IsOpen U) (c : ℂ → ℕ → ℂ) (κ : ℕ)
    (hc : ∀ i < κ + 1, AnalyticOnNhd ℂ (fun x => c x i) U)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (F : ℂ × ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (U ×ˢ sphere 0 ρ))
    (hP : ∀ x ∈ U, ∀ t ∈ sphere 0 ρ,
      (coefficientPolynomial c (κ + 1) x).eval t ≠ 0) :
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞
      (fun z : ℂ × ℂ =>
        (coefficientContourPolynomial c κ z.1 ρ (fun t => F (z.1, t))).eval z.2)
      (U ×ˢ (univ : Set ℂ)) := by
  have hA := analyticOnNhd_coefficientContourPolynomial_joint hU c κ hc ρ hρ F hF hP
  have hC : ContDiffOn ℂ ∞
      (fun z : ℂ × ℂ =>
        (coefficientContourPolynomial c κ z.1 ρ (fun t => F (z.1, t))).eval z.2)
      (U ×ˢ (univ : Set ℂ)) := hA.contDiffOn_of_completeSpace
  exact hC.contMDiffOn

end
end Ueda.Extension
