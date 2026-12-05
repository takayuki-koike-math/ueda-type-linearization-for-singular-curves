module

public import UedaTypeLinearization.LocalExtension.AnnularExtensionBound
public import UedaTypeLinearization.LocalExtension.RankOneExtensionBridge
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# From unbounded holomorphic remainder existence to the actual scalar interface

UNCOMPILED / opt-in Round5 module.

This connects the estimate proved in this directory to the UNCHANGED core
`ScalarBoundedHolomorphicExtension`, on a literal polynomial zero set in a
polydisc. The input `hremainder` is the STILL UNPROVED existence/holomorphicity
part of manuscript Lemma 4.3. It contains NO bound, linearity, or desired
bounded-extension conclusion. A single D is derived uniformly for all input
functions and all their bounds. Thus this is a reduction of G11, not its full
geometric discharge. Construction from the structure sheaf, Weierstrass
preparation, and discriminant/separability remain required.
-/

@[expose] public section

open Set Metric Polynomial
open scoped Manifold ContDiff

namespace Ueda.Extension

noncomputable section

/-- The literal open polydisc, with the same domains as the curve model. -/
def planePolydisc (a b : ℝ) : Set (ℂ × ℂ) := ball 0 a ×ˢ ball 0 b

/-- The reduced analytic interpretation is a separate obligation. Here we
use the actual zero set, with the core's locally ambient-holomorphic functions. -/
def planeCurveSet (p : ℂ → ℂ[X]) (a b : ℝ) : Set (ℂ × ℂ) :=
  {z | z ∈ planePolydisc a b ∧ (p z.1).eval z.2 = 0}

/-- Slice regularity is derived from joint regularity, not added as another
assumption to the scalar extension construction. -/
theorem remainder_slice_differentiable (R : ℂ → ℂ[X]) (a b : ℝ)
    (hR : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞
      (fun z : ℂ × ℂ => (R z.1).eval z.2) (planePolydisc a b))
    (y : ℂ) (hy : ‖y‖ < b) :
    DifferentiableOn ℂ (fun x => (R x).eval y) (ball 0 a) := by
  have hline : ContDiff ℂ ∞ (fun x : ℂ => (x, y)) :=
    contDiff_id.prodMk contDiff_const
  have hs : ContDiffOn ℂ ∞ (fun x => (R x).eval y) (ball 0 a) :=
    hR.contDiffOn.comp hline.contDiffOn
      (fun x hx => ⟨hx, mem_ball_zero_iff.mpr hy⟩)
  exact hs.differentiableOn (by simp)

/-- Genuine boundedness is derived from an UNBOUNDED remainder-existence
hypothesis. Do not label this as a proof of Lemma 4.3 or of Prop.5.1. -/
theorem scalarBoundedExtension_of_holomorphic_remainders
    (p : ℂ → ℂ[X]) (c a b₀ b : ℝ) (hc : 0 < c) (hca : c < a)
    (hb₀ : 0 ≤ b₀) (hbb : b₀ < b) (κ N : ℕ) (hκ : 0 < κ)
    (coeff : ↥(closedAnnulus c a) → ℕ → ℂ)
    (hcoeff : ∀ i, Continuous (fun x => coeff x i))
    (hsep : ∀ x, (coefficientPolynomial coeff N x).Separable)
    (hdegree : ∀ x, (coefficientPolynomial coeff N x).natDegree = κ)
    (hroots : ∀ x z, (coefficientPolynomial coeff N x).eval z = 0 → ‖z‖ ≤ b₀)
    (hmodel : ∀ x : ↥(closedAnnulus c a), p x = coefficientPolynomial coeff N x)
    (hremainder : ∀ f : ℂ × ℂ → ℂ,
      LocallyHolomorphicOnSubset 𝓘(ℂ, ℂ × ℂ) (planeCurveSet p a b) f →
      ∃ R : ℂ → ℂ[X],
        (∀ x, ‖x‖ < a → (R x).degree < (κ : WithBot ℕ)) ∧
        ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞
          (fun z : ℂ × ℂ => (R z.1).eval z.2) (planePolydisc a b) ∧
        EqOn (fun z : ℂ × ℂ => (R z.1).eval z.2) f (planeCurveSet p a b)) :
    ∃ D : ℝ, 0 < D ∧ ScalarBoundedHolomorphicExtension 𝓘(ℂ, ℂ × ℂ)
      (planeCurveSet p a b) (planePolydisc a b) D := by
  obtain ⟨D, hD, hbound⟩ := exists_uniform_bound_for_holomorphic_remainders
    c a b₀ b hc hca hb₀ hbb κ N hκ coeff hcoeff hsep hdegree hroots
  refine ⟨D, hD, ?_⟩
  refine {
    ambient_open := isOpen_ball.prod isOpen_ball
    center_subset := fun _ h => h.1
    factor_nonneg := hD.le
    extend := ?_
  }
  intro f hf M hM hfM
  obtain ⟨R, hRdeg, hRhol, hRvalues⟩ := hremainder f hf
  refine ⟨(fun z : ℂ × ℂ => (R z.1).eval z.2), hRhol, hRvalues, ?_⟩
  have hvals : ∀ x : ↥(closedAnnulus c a), ‖(x : ℂ)‖ < a →
      ∀ z, (coefficientPolynomial coeff N x).eval z = 0 → ‖(R x).eval z‖ ≤ M := by
    intro x hx z hz
    have hzb : ‖z‖ < b := (hroots x z hz).trans_lt hbb
    have hpoint : ((x : ℂ), z) ∈ planeCurveSet p a b := by
      refine ⟨⟨mem_ball_zero_iff.mpr hx, mem_ball_zero_iff.mpr hzb⟩, ?_⟩
      rw [hmodel x]
      exact hz
    have hvalue : (R (x : ℂ)).eval z = f ((x : ℂ), z) := hRvalues hpoint
    rw [hvalue]
    exact hfM _ hpoint
  intro z hz
  exact hbound R M hM hRdeg (remainder_slice_differentiable R a b hRhol) hvals
    z.1 z.2 (mem_ball_zero_iff.mp hz.1) (mem_ball_zero_iff.mp hz.2)

end
end Ueda.Extension
