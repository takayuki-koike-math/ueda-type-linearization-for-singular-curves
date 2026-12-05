module

public import UedaTypeLinearization.LocalExtension.ResultantCertificate
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Vertical regularity of the prescribed equation s=eP

Round10: proof scripts UNCOMPILED in the delivery environment.
The scalar resultant is the determinant constructed in ResultantCertificate.
The vertical derivative is computed for the ACTUAL prescribed equation s,
not for a newly defined function silently substituted for it.

No local inverse, common transverse width, or global covering is assumed or
claimed in this module. The nonzero derivative is the input to the ordinary
inverse function theorem in the following stage of Lemma 4.5.
-/

@[expose] public section

open Set Metric Polynomial Filter
open scoped Topology

namespace Ueda.Extension

noncomputable section

/-- Evaluate the derived scalar Bezout identity at a root. This proves the
vertical polynomial derivative is nonzero, including when other fibres have
colliding roots. No root enumeration is used. -/
theorem eval_derivative_ne_zero_of_coefficientResultant {T : Type*}
    (c : T → ℕ → ℂ) (κ : ℕ) (hκ : 0 < κ) (x : T) (htop : c x κ = 1)
    (hd : coefficientResultant c κ x ≠ 0) (y : ℂ)
    (hy : (coefficientPolynomial c (κ + 1) x).eval y = 0) :
    (coefficientPolynomial c (κ + 1) x).derivative.eval y ≠ 0 := by
  obtain ⟨A, B, _, _, hAB⟩ := exists_scalar_bezout_coefficientResultant c κ hκ x htop
  intro hy'
  have h := congrArg (fun p : ℂ[X] => p.eval y) hAB
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    hy, hy', mul_zero, zero_add] at h
  exact hd h.symm

/-- At a zero of P, differentiation of a unit multiple has just the term
 e(y)P'(y). The actual equality s=eP is only required near the point. -/
theorem hasDerivAt_unit_polynomial_at_root
    (s e : ℂ → ℂ) (p : ℂ[X]) (y : ℂ)
    (he : DifferentiableAt ℂ e y) (hy : p.eval y = 0)
    (hs : s =ᶠ[𝓝 y] (fun t => e t * p.eval t)) :
    HasDerivAt s (e y * p.derivative.eval y) y := by
  have hprod : HasDerivAt (fun t => e t * p.eval t)
      (e y * p.derivative.eval y) y := by
    simpa only [Pi.mul_def, hy, mul_zero, zero_add] using he.hasDerivAt.mul (p.hasDerivAt y)
  exact hprod.congr_of_eventuallyEq hs

/-- Nonvanishing of the derivative of the prescribed defining function,
not merely a zero-set comparison. -/
theorem deriv_unit_polynomial_ne_zero_at_root
    (s e : ℂ → ℂ) (p : ℂ[X]) (y : ℂ)
    (he : DifferentiableAt ℂ e y) (he0 : e y ≠ 0)
    (hy : p.eval y = 0) (hp' : p.derivative.eval y ≠ 0)
    (hs : s =ᶠ[𝓝 y] (fun t => e t * p.eval t)) :
    deriv s y ≠ 0 := by
  rw [(hasDerivAt_unit_polynomial_at_root s e p y he hy hs).deriv]
  exact mul_ne_zero he0 hp'

/-- Apply the computed derivative on a genuine open vertical slice of s=eP.
Analyticity of the unit is ambient analyticity on the SAME product domain. -/
theorem vertical_deriv_ne_zero_of_unit_resultant
    (c : ℂ → ℕ → ℂ) (κ : ℕ) (hκ : 0 < κ)
    (U V : Set ℂ) (hV : IsOpen V) (s e : ℂ × ℂ → ℂ)
    (hE : AnalyticOnNhd ℂ e (U ×ˢ V))
    (he0 : ∀ z ∈ U ×ˢ V, e z ≠ 0)
    (hs : ∀ z ∈ U ×ˢ V,
      s z = e z * (coefficientPolynomial c (κ + 1) z.1).eval z.2)
    (x y : ℂ) (hx : x ∈ U) (hy : y ∈ V) (htop : c x κ = 1)
    (hd : coefficientResultant c κ x ≠ 0) (hs0 : s (x, y) = 0) :
    deriv (fun t => s (x, t)) y ≠ 0 := by
  have hexy : e (x, y) ≠ 0 := he0 (x, y) ⟨hx, hy⟩
  have hroot : (coefficientPolynomial c (κ + 1) x).eval y = 0 := by
    have hmul := (hs (x, y) ⟨hx, hy⟩).symm.trans hs0
    exact (mul_eq_zero.mp hmul).resolve_left hexy
  have hslice := analyticOnNhd_plane_slice e hE hx
  have heq : (fun t => s (x, t)) =ᶠ[𝓝 y]
      (fun t => e (x, t) * (coefficientPolynomial c (κ + 1) x).eval t) := by
    filter_upwards [hV.mem_nhds hy] with t ht
    exact hs (x, t) ⟨hx, ht⟩
  exact deriv_unit_polynomial_ne_zero_at_root (fun t => s (x, t))
    (fun t => e (x, t)) (coefficientPolynomial c (κ + 1) x) y
    (hslice y hy).differentiableAt hexy hroot
    (eval_derivative_ne_zero_of_coefficientResultant c κ hκ x htop hd y hroot) heq

/-- One CLOSED outer horizontal disc supports degree, root containment,
punctured separability, and regularity of the prescribed equation. The
constant is chosen before functions to be extended. No derivative condition
at the central singular fibre x=0 is asserted. -/
theorem exists_prepared_radius_with_vertical_regularity
    (c : ℂ → ℕ → ℂ) (κ : ℕ) (hκ : 0 < κ)
    (R b b₀ : ℝ) (hR : 0 < R) (hb₀ : 0 < b₀)
    (hc : ∀ i < κ + 1, AnalyticOnNhd ℂ (fun x => c x i) (ball 0 R))
    (htop : ∀ x ∈ ball (0 : ℂ) R, c x κ = 1)
    (hc0 : ∀ i < κ, c 0 i = 0)
    (hresultant : ¬ (∀ᶠ x in 𝓝 (0 : ℂ), coefficientResultant c κ x = 0))
    (s e : ℂ × ℂ → ℂ) (hE : AnalyticOnNhd ℂ e (planePolydisc R b))
    (he0 : ∀ z ∈ planePolydisc R b, e z ≠ 0)
    (hs : ∀ z ∈ planePolydisc R b,
      s z = e z * (coefficientPolynomial c (κ + 1) z.1).eval z.2) :
    ∃ aPlus : ℝ, 0 < aPlus ∧ aPlus < R ∧
      (∀ x ∈ closedBall (0 : ℂ) aPlus,
        (coefficientPolynomial c (κ + 1) x).natDegree = κ) ∧
      (∀ x ∈ closedBall (0 : ℂ) aPlus, x ≠ 0 →
        (coefficientPolynomial c (κ + 1) x).Separable) ∧
      (∀ x ∈ closedBall (0 : ℂ) aPlus, ∀ y,
        (coefficientPolynomial c (κ + 1) x).eval y = 0 → ‖y‖ < b₀) ∧
      (∀ x ∈ closedBall (0 : ℂ) aPlus, x ≠ 0 → ∀ y ∈ ball (0 : ℂ) b,
        s (x, y) = 0 → deriv (fun t => s (x, t)) y ≠ 0) := by
  obtain ⟨aPlus, haPlus, haR, hdeg, hsep, hroots⟩ :=
    exists_prepared_radius_of_resultant c κ hκ R hR hc htop hc0 hresultant b₀ hb₀
  refine ⟨aPlus, haPlus, haR, hdeg, hsep, hroots, ?_⟩
  intro x hx hx0 y hy hs0
  have hxR : x ∈ ball (0 : ℂ) R :=
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt haR)
  have hd : coefficientResultant c κ x ≠ 0 :=
    (coefficientResultant_ne_zero_iff_separable c κ hκ x (htop x hxR)).mpr
      (hsep x hx hx0)
  exact vertical_deriv_ne_zero_of_unit_resultant c κ hκ
    (ball 0 R) (ball 0 b) isOpen_ball s e hE he0 hs x y hxR hy (htop x hxR) hd hs0

end
end Ueda.Extension
