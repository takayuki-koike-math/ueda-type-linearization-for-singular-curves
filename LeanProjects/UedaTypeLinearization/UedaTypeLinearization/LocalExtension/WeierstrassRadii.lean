module

public import UedaTypeLinearization.LocalExtension.MonicRootLocalization
public import UedaTypeLinearization.LocalExtension.SteinRemainderBridge
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# From prepared coefficient data and a Bezout certificate to a single local model

Round9 / new and UNCOMPILED at delivery.

This file proves the radius selection; the coefficient presentation and the
analytic Bezout certificate are EXPLICIT INPUTS. A certificate
  A_x P_x + B_x P'_x = C(d(x))
with analytic d of nonzero germ is the algebraic form that a reduced
Weierstrass/resultant construction should supply. The code does not claim to
have constructed this certificate, or a Weierstrass preparation, from an
arbitrary reduced curve. No such existence is introduced as a global axiom or
silently appended to BG-001. See MATHEMATICAL_SCOPE.md.

Isolation of zeros, exact degree, root containment on a CLOSED outer disk,
and the smaller horizontal domain are derived. The existing bounded extension
theorem is then called; its root/degree/separability inputs are not postulated
anew. All radii are chosen before the function to be extended.
-/

@[expose] public section

open Set Metric Polynomial Filter
open scoped Topology Manifold ContDiff

namespace Ueda.Extension

noncomputable section

/-- An analytic function of nonzero germ has no zero on some punctured disk.
The function may vanish to positive order at the origin. -/
theorem exists_punctured_nonvanishing_radius (d : ℂ → ℂ)
    (hd : AnalyticAt ℂ d 0) (hnotzero : ¬ (∀ᶠ x in 𝓝 (0 : ℂ), d x = 0)) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball (0 : ℂ) r, x ≠ 0 → d x ≠ 0 := by
  have hpunct : ∀ᶠ x in 𝓝[≠] (0 : ℂ), d x ≠ 0 :=
    hd.eventually_eq_zero_or_eventually_ne_zero.resolve_left hnotzero
  rw [eventually_nhdsWithin_iff] at hpunct
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hpunct
  refine ⟨r, hr, ?_⟩
  intro x hx hx0
  exact hball x hx (by simpa only [mem_compl_iff, mem_singleton_iff] using hx0)

/-- Normalize an actual polynomial Bezout identity when its scalar right
side is nonzero. This proves separability instead of naming it as an input. -/
theorem separable_of_scalar_bezout (p A B : ℂ[X]) (d : ℂ) (hd : d ≠ 0)
    (hbezout : A * p + B * p.derivative = C d) : p.Separable := by
  rw [Polynomial.separable_def]
  refine ⟨C d⁻¹ * A, C d⁻¹ * B, ?_⟩
  calc
    (C d⁻¹ * A) * p + (C d⁻¹ * B) * p.derivative =
        C d⁻¹ * (A * p + B * p.derivative) := by ring
    _ = 1 := by rw [hbezout, ← map_mul, inv_mul_cancel₀ hd, map_one]

/-- The entire CLOSED outer parameter disk has the same root bound and
exact degree; the punctured part is separable. These outputs are produced
on one radius, not on function-dependent or degree-dependent domains. -/
theorem exists_prepared_coefficient_radius
    (c : ℂ → ℕ → ℂ) (κ : ℕ) (R : ℝ) (hR : 0 < R)
    (hc : ∀ i < κ + 1, AnalyticOnNhd ℂ (fun x => c x i) (ball 0 R))
    (htop : ∀ x ∈ ball (0 : ℂ) R, c x κ = 1)
    (hc0 : ∀ i < κ, c 0 i = 0)
    (d : ℂ → ℂ) (hd : AnalyticAt ℂ d 0)
    (hnotzero : ¬ (∀ᶠ x in 𝓝 (0 : ℂ), d x = 0))
    (A B : ℂ → ℂ[X])
    (hbezout : ∀ x ∈ ball (0 : ℂ) R,
      A x * coefficientPolynomial c (κ + 1) x +
        B x * (coefficientPolynomial c (κ + 1) x).derivative = C (d x))
    (b₀ : ℝ) (hb₀ : 0 < b₀) :
    ∃ aPlus : ℝ, 0 < aPlus ∧ aPlus < R ∧
      (∀ x ∈ closedBall (0 : ℂ) aPlus,
        (coefficientPolynomial c (κ + 1) x).natDegree = κ) ∧
      (∀ x ∈ closedBall (0 : ℂ) aPlus, x ≠ 0 →
        (coefficientPolynomial c (κ + 1) x).Separable) ∧
      (∀ x ∈ closedBall (0 : ℂ) aPlus, ∀ y,
        (coefficientPolynomial c (κ + 1) x).eval y = 0 → ‖y‖ < b₀) := by
  have hzeroR : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  obtain ⟨rRoot, hrRoot, hroot⟩ := exists_root_containment_radius c κ
    (fun i hi => (hc i (by omega) 0 hzeroR).continuousAt) hc0 b₀ hb₀
  obtain ⟨rSep, hrSep, hsep⟩ := exists_punctured_nonvanishing_radius d hd hnotzero
  let aPlus : ℝ := min R (min rRoot rSep) / 2
  have hmin : 0 < min R (min rRoot rSep) := lt_min hR (lt_min hrRoot hrSep)
  have haPlus : 0 < aPlus := half_pos hmin
  have hsmall : aPlus < min R (min rRoot rSep) := half_lt_self hmin
  have haR : aPlus < R := hsmall.trans_le (min_le_left _ _)
  have haRoot : aPlus < rRoot :=
    hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have haSep : aPlus < rSep :=
    hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have houter (x : ℂ) (hx : x ∈ closedBall (0 : ℂ) aPlus) : x ∈ ball 0 R :=
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt haR)
  refine ⟨aPlus, haPlus, haR, ?_, ?_, ?_⟩
  · intro x hx
    exact coefficientPolynomial_natDegree_of_top_one c κ x (htop x (houter x hx))
  · intro x hx hx0
    have hdx : d x ≠ 0 := hsep x
      (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt haSep)) hx0
    exact separable_of_scalar_bezout _ (A x) (B x) (d x) hdx (hbezout x (houter x hx))
  · intro x hx y hy
    exact hroot x
      (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt haRoot))
      (htop x (houter x hx)) y hy

/-- Fix the vertical extension radius b first. A single outer horizontal
radius works for every smaller positive a. For each a, D is fixed BEFORE all
input functions by the existing Round8 theorem. No extra hroots, hdegree,
hsep, hremainder or bounded-extension input is requested. -/
theorem exists_bounded_extension_radius_of_prepared_coefficients
    (hStein : Ueda.Background.PolydiscSteinExtension)
    (c : ℂ → ℕ → ℂ) (κ : ℕ) (hκ : 0 < κ)
    (R b : ℝ) (hR : 0 < R) (hb : 0 < b)
    (hc : ∀ i < κ + 1, AnalyticOnNhd ℂ (fun x => c x i) (ball 0 R))
    (htop : ∀ x ∈ ball (0 : ℂ) R, c x κ = 1)
    (hc0 : ∀ i < κ, c 0 i = 0)
    (d : ℂ → ℂ) (hd : AnalyticAt ℂ d 0)
    (hnotzero : ¬ (∀ᶠ x in 𝓝 (0 : ℂ), d x = 0))
    (A B : ℂ → ℂ[X])
    (hbezout : ∀ x ∈ ball (0 : ℂ) R,
      A x * coefficientPolynomial c (κ + 1) x +
        B x * (coefficientPolynomial c (κ + 1) x).derivative = C (d x)) :
    ∃ aPlus : ℝ, 0 < aPlus ∧ aPlus < R ∧
      ∀ a : ℝ, 0 < a → a < aPlus →
        ∃ D : ℝ, 0 < D ∧ ScalarBoundedHolomorphicExtension 𝓘(ℂ, ℂ × ℂ)
          (planeCurveSet (coefficientPolynomial c (κ + 1)) a b) (planePolydisc a b) D := by
  obtain ⟨aPlus, haPlus, haR, hdegree, hsep, hroots⟩ :=
    exists_prepared_coefficient_radius c κ R hR hc htop hc0 d hd hnotzero A B hbezout
      (b / 2) (half_pos hb)
  refine ⟨aPlus, haPlus, haR, ?_⟩
  intro a ha haa
  apply scalarBoundedExtension_of_polydiscStein hStein c κ hκ a aPlus (b / 2) b
    ha haa (half_pos hb).le (half_lt_self hb)
  · intro i hi
    exact (hc i hi).mono (ball_subset_ball haR.le)
  · intro x hx hx0
    exact hsep x (ball_subset_closedBall hx) hx0
  · intro x hx
    exact hdegree x (ball_subset_closedBall hx)
  · intro x hx y hy
    exact (hroots x (ball_subset_closedBall hx) y hy).le

/-- A nowhere zero unit does not change the literal curve set. This is just
an equality of sets, not a statement identifying analytic ideal sheaves. -/
theorem planeCurveSet_eq_unit_factor_zeroSet
    (p : ℂ → ℂ[X]) (s e : ℂ × ℂ → ℂ) (a b : ℝ)
    (he : ∀ z ∈ planePolydisc a b, e z ≠ 0)
    (hs : ∀ z ∈ planePolydisc a b, s z = e z * (p z.1).eval z.2) :
    planeCurveSet p a b = {z | z ∈ planePolydisc a b ∧ s z = 0} := by
  ext z
  constructor
  · rintro ⟨hz, hp⟩
    exact ⟨hz, by rw [hs z hz, hp, mul_zero]⟩
  · rintro ⟨hz, hs0⟩
    refine ⟨hz, ?_⟩
    rw [hs z hz] at hs0
    exact (mul_eq_zero.mp hs0).resolve_left (he z hz)

/-- Transport the derived extension to the zero set of the prescribed
s=eP, on exactly the same chosen domains. Existence of e,P and the Bezout
certificate from arbitrary reduced analytic germs is NOT asserted here. -/
theorem exists_bounded_extension_radius_of_unit_preparation
    (hStein : Ueda.Background.PolydiscSteinExtension)
    (c : ℂ → ℕ → ℂ) (κ : ℕ) (hκ : 0 < κ)
    (R b : ℝ) (hR : 0 < R) (hb : 0 < b)
    (hc : ∀ i < κ + 1, AnalyticOnNhd ℂ (fun x => c x i) (ball 0 R))
    (htop : ∀ x ∈ ball (0 : ℂ) R, c x κ = 1)
    (hc0 : ∀ i < κ, c 0 i = 0)
    (d : ℂ → ℂ) (hd : AnalyticAt ℂ d 0)
    (hnotzero : ¬ (∀ᶠ x in 𝓝 (0 : ℂ), d x = 0))
    (A B : ℂ → ℂ[X])
    (hbezout : ∀ x ∈ ball (0 : ℂ) R,
      A x * coefficientPolynomial c (κ + 1) x +
        B x * (coefficientPolynomial c (κ + 1) x).derivative = C (d x))
    (s e : ℂ × ℂ → ℂ)
    (he : ∀ z ∈ planePolydisc R b, e z ≠ 0)
    (hs : ∀ z ∈ planePolydisc R b,
      s z = e z * (coefficientPolynomial c (κ + 1) z.1).eval z.2) :
    ∃ aPlus : ℝ, 0 < aPlus ∧ aPlus < R ∧
      ∀ a : ℝ, 0 < a → a < aPlus →
        ∃ D : ℝ, 0 < D ∧ ScalarBoundedHolomorphicExtension 𝓘(ℂ, ℂ × ℂ)
          {z | z ∈ planePolydisc a b ∧ s z = 0} (planePolydisc a b) D := by
  obtain ⟨aPlus, haPlus, haR, hExt⟩ :=
    exists_bounded_extension_radius_of_prepared_coefficients hStein c κ hκ R b hR hb
      hc htop hc0 d hd hnotzero A B hbezout
  refine ⟨aPlus, haPlus, haR, ?_⟩
  intro a ha haa
  obtain ⟨D, hD, hE⟩ := hExt a ha haa
  have hsub : planePolydisc a b ⊆ planePolydisc R b := by
    intro z hz
    exact ⟨ball_subset_ball (haa.trans haR).le hz.1, hz.2⟩
  have hsets := planeCurveSet_eq_unit_factor_zeroSet
    (coefficientPolynomial c (κ + 1)) s e a b
    (fun z hz => he z (hsub hz)) (fun z hz => hs z (hsub hz))
  exact ⟨D, hD, hsets ▸ hE⟩

end
end Ueda.Extension
