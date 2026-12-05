module

public import UedaTypeLinearization.LocalExtension.PlaneRemainder

/-!
# BG-001: ordinary Stein extension, and a proved bounded-remainder bridge

Round8 / uncompiled at delivery.

The ONLY external mathematical input introduced here is the precise proposition
`Ueda.Background.PolydiscSteinExtension`. It is the agreed Cartan-B extension
corollary for reduced analytic ZERO SETS in open polydiscs. The local functions
are the core's `LocallyHolomorphicOnSubset`, i.e. locally ambient holomorphic
functions; no normalization functions or nonreduced structure are substituted.
The ambient representative is analytic on the SAME domain. Its norm, linearity
of its choice, the remainder, and the final bound are NOT assumed.

There is no global axiom and no supplied proof of this background proposition.
Every use is through an explicit theorem argument. See BG001_FORMAL_REGISTER.md
for the exact source/semantic boundary. Conditions for the coefficient model
are still explicit; no PreparedCover or main-theorem conclusion is assumed.
-/

@[expose] public section

open Set Metric Polynomial
open scoped Topology ContDiff Manifold

namespace Ueda.Background

/-- BG-001-POLYDISC. Standard Stein extension written directly in the actual
function model. A zero set carries its reduced analytic function interpretation.
`AnalyticOnNhd` is used on the open polydisc. Local complex `ContMDiffOn` in the
input is the existing finite-dimensional holomorphic-function model.
No boundedness, linear selection, polynomial remainder, or cover is part of
this statement. The proposition itself is NOT proved in this project. -/
def PolydiscSteinExtension : Prop :=
  ∀ (a b : ℝ), 0 < a → 0 < b → ∀ (g f : ℂ × ℂ → ℂ),
    AnalyticOnNhd ℂ g (Extension.planePolydisc a b) →
    LocallyHolomorphicOnSubset 𝓘(ℂ, ℂ × ℂ)
      {z | z ∈ Extension.planePolydisc a b ∧ g z = 0} f →
    ∃ F : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ F (Extension.planePolydisc a b) ∧
      EqOn F f {z | z ∈ Extension.planePolydisc a b ∧ g z = 0}

end Ueda.Background

namespace Ueda.Extension

noncomputable section

/-- Polynomial evaluation is jointly analytic on the actual polydisc. -/
theorem analyticOnNhd_coefficientPolynomial_plane
    (c : ℂ → ℕ → ℂ) (κ : ℕ) (a b : ℝ)
    (hc : ∀ i < κ + 1, AnalyticOnNhd ℂ (fun x => c x i) (ball 0 a)) :
    AnalyticOnNhd ℂ
      (fun z : ℂ × ℂ => (coefficientPolynomial c (κ + 1) z.1).eval z.2)
      (planePolydisc a b) := by
  have hd : ∀ i < κ + 1,
      AnalyticOnNhd ℂ (fun z : ℂ × ℂ => c z.1 i) (planePolydisc a b) := by
    intro i hi
    exact (hc i hi).comp analyticOnNhd_fst (fun z hz => hz.1)
  simpa only [coefficientPolynomial_comp_parameter] using
    analyticOnNhd_coefficientPolynomial_eval_substitution
      (fun z : ℂ × ℂ => c z.1) (analyticOnNhd_snd :
        AnalyticOnNhd ℂ (fun z : ℂ × ℂ => z.2) (planePolydisc a b)) (κ + 1) hd

/-- The unbounded remainder-existence input is DERIVED from BG-001 plus the
explicit coefficient model. The circle is selected between b0 and b, not from
f or a norm bound. The output is the original contour polynomial. -/
theorem exists_planeRemainder_of_polydiscStein
    (hStein : Ueda.Background.PolydiscSteinExtension)
    (c : ℂ → ℕ → ℂ) (κ : ℕ) (a b₀ b : ℝ) (ha : 0 < a)
    (hb₀ : 0 ≤ b₀) (hbb : b₀ < b)
    (hc : ∀ i < κ + 1, AnalyticOnNhd ℂ (fun x => c x i) (ball 0 a))
    (hroots : ∀ x ∈ ball 0 a, ∀ y,
      (coefficientPolynomial c (κ + 1) x).eval y = 0 → ‖y‖ ≤ b₀)
    (f : ℂ × ℂ → ℂ)
    (hf : LocallyHolomorphicOnSubset 𝓘(ℂ, ℂ × ℂ)
      (planeCurveSet (coefficientPolynomial c (κ + 1)) a b) f) :
    Nonempty (PlaneRemainder (coefficientPolynomial c (κ + 1)) κ a b f) := by
  obtain ⟨ρ, hbρ, hρb⟩ := exists_between hbb
  have hρ : 0 < ρ := hb₀.trans_lt hbρ
  have hb : 0 < b := hb₀.trans_lt hbb
  obtain ⟨F, hF, hFf⟩ := hStein a b ha hb
    (fun z => (coefficientPolynomial c (κ + 1) z.1).eval z.2) f
    (analyticOnNhd_coefficientPolynomial_plane c κ a b hc) hf
  exact ⟨(planeRemainderOfAmbient c κ a b₀ ρ b hc hρ hbρ hρb hroots F hF).changeInput hFf⟩

/-- The exact old `hremainder` interface, now supplied rather than assumed.
This is a derivation under BG-001, not a proof of Cartan's theorem. -/
theorem holomorphic_remainders_of_polydiscStein
    (hStein : Ueda.Background.PolydiscSteinExtension)
    (c : ℂ → ℕ → ℂ) (κ : ℕ) (a b₀ b : ℝ) (ha : 0 < a)
    (hb₀ : 0 ≤ b₀) (hbb : b₀ < b)
    (hc : ∀ i < κ + 1, AnalyticOnNhd ℂ (fun x => c x i) (ball 0 a))
    (hroots : ∀ x ∈ ball 0 a, ∀ y,
      (coefficientPolynomial c (κ + 1) x).eval y = 0 → ‖y‖ ≤ b₀) :
    ∀ f : ℂ × ℂ → ℂ,
      LocallyHolomorphicOnSubset 𝓘(ℂ, ℂ × ℂ)
        (planeCurveSet (coefficientPolynomial c (κ + 1)) a b) f →
      ∃ R : ℂ → ℂ[X],
        (∀ x, ‖x‖ < a → (R x).degree < (κ : WithBot ℕ)) ∧
        ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞
          (fun z : ℂ × ℂ => (R z.1).eval z.2) (planePolydisc a b) ∧
        EqOn (fun z : ℂ × ℂ => (R z.1).eval z.2) f
          (planeCurveSet (coefficientPolynomial c (κ + 1)) a b) := by
  intro f hf
  obtain ⟨R⟩ := exists_planeRemainder_of_polydiscStein hStein c κ a b₀ b
    ha hb₀ hbb hc hroots f hf
  exact ⟨R.family, (fun x hx => R.degree_lt x (mem_ball_zero_iff.mpr hx)),
    R.holomorphic, R.restrict_eq⟩

/-- Equality of finite coefficient lists implies equality of their polynomials,
even when the parameter spaces differ. -/
theorem coefficientPolynomial_congr_coefficients {B D : Type*}
    (c : B → ℕ → ℂ) (d : D → ℕ → ℂ) (n : ℕ) (x : B) (y : D)
    (h : ∀ i < n, c x i = d y i) :
    coefficientPolynomial c n x = coefficientPolynomial d n y := by
  revert h
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    simp only [coefficientPolynomial,
      ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))), h n (Nat.lt_succ_self n)]

/-- Same-domain bounded extension under the agreed background and explicit
Weierstrass-style coefficient conditions. The estimate D is before the input
function and ALL of its norm bounds. `hremainder`, root separation, and a
bounded or linear choice of the first extension are NOT inputs.

The all-roots condition and simple punctured fibres are still explicit model
conditions; deriving them from a reduced curve is a subsequent geometric task.
-/
theorem scalarBoundedExtension_of_polydiscStein
    (hStein : Ueda.Background.PolydiscSteinExtension)
    (c : ℂ → ℕ → ℂ) (κ : ℕ) (hκ : 0 < κ)
    (a aPlus b₀ b : ℝ) (ha : 0 < a) (haa : a < aPlus)
    (hb₀ : 0 ≤ b₀) (hbb : b₀ < b)
    (hc : ∀ i < κ + 1, AnalyticOnNhd ℂ (fun x => c x i) (ball 0 aPlus))
    (hsep : ∀ x ∈ ball 0 aPlus, x ≠ 0 →
      (coefficientPolynomial c (κ + 1) x).Separable)
    (hdegree : ∀ x ∈ ball 0 aPlus,
      (coefficientPolynomial c (κ + 1) x).natDegree = κ)
    (hroots : ∀ x ∈ ball 0 aPlus, ∀ y,
      (coefficientPolynomial c (κ + 1) x).eval y = 0 → ‖y‖ ≤ b₀) :
    ∃ D : ℝ, 0 < D ∧ ScalarBoundedHolomorphicExtension 𝓘(ℂ, ℂ × ℂ)
      (planeCurveSet (coefficientPolynomial c (κ + 1)) a b) (planePolydisc a b) D := by
  let r : ℝ := a / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hra : r < a := by dsimp [r]; linarith
  have hinner : ball (0 : ℂ) a ⊆ ball 0 aPlus := by
    intro x hx
    exact mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hx).trans haa)
  have houter (x : ↥(closedAnnulus r a)) : (x : ℂ) ∈ ball 0 aPlus :=
    mem_ball_zero_iff.mpr (x.property.2.trans_lt haa)
  let d : ↥(closedAnnulus r a) → ℕ → ℂ :=
    fun x i => if i < κ + 1 then c (x : ℂ) i else 0
  have hd : ∀ i, Continuous (fun x => d x i) := by
    intro i
    by_cases hi : i < κ + 1
    · have hci : Continuous (fun x : ↥(closedAnnulus r a) => c (x : ℂ) i) := by
        apply continuous_iff_continuousAt.mpr
        intro x
        exact ((hc i hi) (x : ℂ) (houter x)).continuousAt.comp
          continuous_subtype_val.continuousAt
      simpa only [d, if_pos hi] using hci
    · simpa only [d, if_neg hi] using
        (continuous_const : Continuous (fun _ : ↥(closedAnnulus r a) => (0 : ℂ)))
  have hmodel (x : ↥(closedAnnulus r a)) :
      coefficientPolynomial c (κ + 1) (x : ℂ) = coefficientPolynomial d (κ + 1) x := by
    apply coefficientPolynomial_congr_coefficients
    intro i hi
    simp only [d, if_pos hi]
  apply scalarBoundedExtension_of_holomorphic_remainders
    (coefficientPolynomial c (κ + 1)) r a b₀ b hr hra hb₀ hbb κ (κ + 1) hκ d hd
  · intro x
    rw [← hmodel x]
    apply hsep (x : ℂ) (houter x)
    intro hz
    have hx := x.property.1
    rw [hz, norm_zero] at hx
    exact (not_le_of_gt hr) hx
  · intro x
    rw [← hmodel x]
    exact hdegree (x : ℂ) (houter x)
  · intro x y hy
    rw [← hmodel x] at hy
    exact hroots (x : ℂ) (houter x) y hy
  · exact hmodel
  · exact holomorphic_remainders_of_polydiscStein hStein c κ a b₀ b ha hb₀ hbb
      (fun i hi => (hc i hi).mono hinner)
      (fun x hx y hy => hroots x (hinner hx) y hy)

end
end Ueda.Extension
