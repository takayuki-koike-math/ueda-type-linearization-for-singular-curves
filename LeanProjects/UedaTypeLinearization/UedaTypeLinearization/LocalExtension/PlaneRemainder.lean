module

public import UedaTypeLinearization.LocalExtension.CauchyRemainder
public import UedaTypeLinearization.LocalExtension.CoefficientHolomorphy
public import UedaTypeLinearization.LocalExtension.RemainderExtensionBridge
public import UedaTypeLinearization.LocalExtension.RemainderUniqueness

/-!
# Actual remainders on the original polydisc

Round8 / uncompiled at delivery. No new background proposition is used here.
An ambient analytic representative and a fixed inner circle give a remainder
on the SAME full polydisc. Root bounds place the curve inside the circle, but
the remainder's domain is not shrunk. Uniqueness and linearity are conclusions,
not assumptions on the representative or on how it was selected.
-/

@[expose] public section

open Set Metric Polynomial
open scoped BigOperators Manifold ContDiff

namespace Ueda.Extension

noncomputable section

/-- A concrete OUTPUT of the remainder construction. This structure is never
part of the Stein background input. -/
structure PlaneRemainder (p : ℂ → ℂ[X]) (κ : ℕ) (a b : ℝ)
    (f : ℂ × ℂ → ℂ) where
  family : ℂ → ℂ[X]
  degree_lt : ∀ x ∈ ball 0 a, (family x).degree < (κ : WithBot ℕ)
  coeff_analytic : ∀ j, AnalyticOnNhd ℂ (fun x => (family x).coeff j) (ball 0 a)
  holomorphic : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞
    (fun z : ℂ × ℂ => (family z.1).eval z.2) (planePolydisc a b)
  restrict_eq : EqOn (fun z : ℂ × ℂ => (family z.1).eval z.2) f
    (planeCurveSet p a b)

/-- The coefficients of the ACTUAL finite polynomial are analytic, including
indices beyond its degree bound. -/
theorem analyticOnNhd_coefficientContourPolynomial_coeff
    {U : Set ℂ} (hU : IsOpen U) (c : ℂ → ℕ → ℂ) (κ : ℕ)
    (hc : ∀ i < κ + 1, AnalyticOnNhd ℂ (fun x => c x i) U)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (F : ℂ × ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (U ×ˢ sphere 0 ρ))
    (hP : ∀ x ∈ U, ∀ t ∈ sphere 0 ρ,
      (coefficientPolynomial c (κ + 1) x).eval t ≠ 0) (j : ℕ) :
    AnalyticOnNhd ℂ
      (fun x => (coefficientContourPolynomial c κ x ρ (fun t => F (x, t))).coeff j) U := by
  have ht (i : ℕ) : AnalyticOnNhd ℂ
      (fun x => coefficientContourCoefficient c κ x ρ (fun t => F (x, t)) i *
        (X ^ i : ℂ[X]).coeff j) U :=
    (analyticOnNhd_coefficientContourCoefficient hU c κ hc ρ hρ F hF hP i).mul
      analyticOnNhd_const
  have hs := (Finset.range κ).analyticOnNhd_fun_sum (fun i _ => ht i)
  simpa only [coefficientContourPolynomial, Polynomial.finsetSum_coeff,
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] using hs

/-- Restriction to a vertical complex line preserves analyticity. -/
theorem analyticOnNhd_plane_slice {U V : Set ℂ} (F : ℂ × ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (U ×ˢ V)) {x : ℂ} (hx : x ∈ U) :
    AnalyticOnNhd ℂ (fun t => F (x, t)) V := by
  exact hF.comp (AnalyticOnNhd.prod analyticOnNhd_const analyticOnNhd_id)
    (fun t ht => ⟨hx, ht⟩)

/-- The explicit Round6 integral supplies a remainder on the full original
polydisc. The inequalities b0 < rho < b are chosen independently of F. -/
def planeRemainderOfAmbient
    (c : ℂ → ℕ → ℂ) (κ : ℕ) (a b₀ ρ b : ℝ)
    (hc : ∀ i < κ + 1, AnalyticOnNhd ℂ (fun x => c x i) (ball 0 a))
    (hρ : 0 < ρ) (hbρ : b₀ < ρ) (hρb : ρ < b)
    (hroots : ∀ x ∈ ball 0 a, ∀ y,
      (coefficientPolynomial c (κ + 1) x).eval y = 0 → ‖y‖ ≤ b₀)
    (F : ℂ × ℂ → ℂ) (hF : AnalyticOnNhd ℂ F (planePolydisc a b)) :
    PlaneRemainder (coefficientPolynomial c (κ + 1)) κ a b F := by
  have hcircleSub : ball (0 : ℂ) a ×ˢ sphere (0 : ℂ) ρ ⊆ planePolydisc a b := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    have ht : ‖z.2‖ = ρ := by simpa only [mem_sphere, dist_zero_right] using hz.2
    exact mem_ball_zero_iff.mpr (ht.trans_lt hρb)
  have hFc := hF.mono hcircleSub
  have hP : ∀ x ∈ ball (0 : ℂ) a, ∀ t ∈ sphere (0 : ℂ) ρ,
      (coefficientPolynomial c (κ + 1) x).eval t ≠ 0 := by
    intro x hx t ht hzero
    have htρ : ‖t‖ = ρ := by simpa only [mem_sphere, dist_zero_right] using ht
    have hb := hroots x hx t hzero
    rw [htρ] at hb
    exact (not_le_of_gt hbρ) hb
  refine {
    family := fun x => coefficientContourPolynomial c κ x ρ (fun t => F (x, t))
    degree_lt := fun x _ => coefficientContourPolynomial_degree_lt c κ x ρ _
    coeff_analytic := fun j => analyticOnNhd_coefficientContourPolynomial_coeff
      isOpen_ball c κ hc ρ hρ.le F hFc hP j
    holomorphic := (contMDiffOn_coefficientContourPolynomial_joint isOpen_ball
      c κ hc ρ hρ.le F hFc hP).mono (fun z hz => ⟨hz.1, mem_univ _⟩)
    restrict_eq := ?_
  }
  intro z hz
  have hs : AnalyticOnNhd ℂ (fun t => F (z.1, t)) (closedBall 0 ρ) :=
    (analyticOnNhd_plane_slice F hF hz.1.1).mono (fun t ht =>
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp ht).trans_lt hρb))
  exact coefficientContourPolynomial_eval_eq_of_root c κ z.1 ρ hρ _ hs
    (hP z.1 hz.1.1) z.2
    (mem_ball_zero_iff.mpr ((hroots z.1 hz.1.1 z.2 hz.2).trans_lt hbρ)) hz.2

/-- Changing only the values outside the curve does not change the output
properties. No new analytic representative is postulated. -/
def PlaneRemainder.changeInput {p : ℂ → ℂ[X]} {κ : ℕ} {a b : ℝ}
    {f g : ℂ × ℂ → ℂ} (R : PlaneRemainder p κ a b f)
    (hfg : EqOn f g (planeCurveSet p a b)) : PlaneRemainder p κ a b g where
  family := R.family
  degree_lt := R.degree_lt
  coeff_analytic := R.coeff_analytic
  holomorphic := R.holomorphic
  restrict_eq := fun z hz => (R.restrict_eq hz).trans (hfg hz)

/-- Uniqueness on the full parameter disk, including the exceptional fibre.
Z is an arbitrary thin exceptional set, not a branch numbering. -/
theorem PlaneRemainder.unique {p : ℂ → ℂ[X]} {κ : ℕ} {a b : ℝ}
    {f g : ℂ × ℂ → ℂ} (R : PlaneRemainder p κ a b f) (S : PlaneRemainder p κ a b g)
    (Z : Set ℂ) (hZ : interior Z = ∅)
    (hp : ∀ x ∈ ball 0 a, x ∉ Z → (p x).Separable)
    (hκ : ∀ x ∈ ball 0 a, x ∉ Z → (p x).natDegree = κ)
    (hroots : ∀ x ∈ ball 0 a, ∀ y, (p x).eval y = 0 → ‖y‖ < b)
    (hfg : EqOn f g (planeCurveSet p a b)) :
    EqOn R.family S.family (ball 0 a) := by
  apply remainderFamily_unique (ball 0 a) Z isOpen_ball hZ p R.family S.family κ
    hp hκ R.degree_lt S.degree_lt
    (fun j => (R.coeff_analytic j).continuousOn)
    (fun j => (S.coeff_analytic j).continuousOn)
  intro x hx _ y hy
  have hxy : (x, y) ∈ planeCurveSet p a b :=
    ⟨⟨hx, mem_ball_zero_iff.mpr (hroots x hx y hy)⟩, hy⟩
  exact (R.restrict_eq hxy).trans ((hfg hxy).trans (S.restrict_eq hxy).symm)

/-- Additivity follows from uniqueness even if the three ambient
representatives were selected independently and nonlinearly. -/
theorem PlaneRemainder.add_eq {p : ℂ → ℂ[X]} {κ : ℕ} {a b : ℝ}
    {f g : ℂ × ℂ → ℂ} (R : PlaneRemainder p κ a b f) (S : PlaneRemainder p κ a b g)
    (T : PlaneRemainder p κ a b (fun z => f z + g z))
    (Z : Set ℂ) (hZ : interior Z = ∅)
    (hp : ∀ x ∈ ball 0 a, x ∉ Z → (p x).Separable)
    (hκ : ∀ x ∈ ball 0 a, x ∉ Z → (p x).natDegree = κ)
    (hroots : ∀ x ∈ ball 0 a, ∀ y, (p x).eval y = 0 → ‖y‖ < b) :
    EqOn T.family (fun x => R.family x + S.family x) (ball 0 a) := by
  apply remainderFamily_add (ball 0 a) Z isOpen_ball hZ p R.family S.family T.family κ
    hp hκ R.degree_lt S.degree_lt T.degree_lt
    (fun j => (R.coeff_analytic j).continuousOn)
    (fun j => (S.coeff_analytic j).continuousOn)
    (fun j => (T.coeff_analytic j).continuousOn)
  intro x hx _ y hy
  have hxy : (x, y) ∈ planeCurveSet p a b :=
    ⟨⟨hx, mem_ball_zero_iff.mpr (hroots x hx y hy)⟩, hy⟩
  exact (T.restrict_eq hxy).trans (congrArg₂ (fun u v : ℂ => u + v)
    (R.restrict_eq hxy).symm (S.restrict_eq hxy).symm)

/-- Scalar linearity is likewise independent of the choice of ambient
extension. This is an equality on the parameter disk, not outside it. -/
theorem PlaneRemainder.smul_eq {p : ℂ → ℂ[X]} {κ : ℕ} {a b : ℝ}
    {f : ℂ × ℂ → ℂ} (R : PlaneRemainder p κ a b f) (z : ℂ)
    (T : PlaneRemainder p κ a b (fun w => z * f w))
    (Z : Set ℂ) (hZ : interior Z = ∅)
    (hp : ∀ x ∈ ball 0 a, x ∉ Z → (p x).Separable)
    (hκ : ∀ x ∈ ball 0 a, x ∉ Z → (p x).natDegree = κ)
    (hroots : ∀ x ∈ ball 0 a, ∀ y, (p x).eval y = 0 → ‖y‖ < b) :
    EqOn T.family (fun x => z • R.family x) (ball 0 a) := by
  apply remainderFamily_smul (ball 0 a) Z isOpen_ball hZ p R.family T.family κ z
    hp hκ R.degree_lt T.degree_lt
    (fun j => (R.coeff_analytic j).continuousOn)
    (fun j => (T.coeff_analytic j).continuousOn)
  intro x hx _ y hy
  have hxy : (x, y) ∈ planeCurveSet p a b :=
    ⟨⟨hx, mem_ball_zero_iff.mpr (hroots x hx y hy)⟩, hy⟩
  exact (T.restrict_eq hxy).trans (congrArg (fun u : ℂ => z * u) (R.restrict_eq hxy).symm)

end
end Ueda.Extension
