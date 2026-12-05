module

public import UedaTypeLinearization.LocalExtension.UniformRootSeparation
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Root containment from small lower coefficients

Round9 / new and UNCOMPILED at delivery.
No root labelling, root-continuity theorem, Weierstrass theorem, or new
background proposition is assumed. The elementary majorant below derives
root containment from continuity of the lower coefficients at zero. It is
valid for any prescribed positive vertical radius, and for multiple roots.

This is the radius-selection step AFTER a monic coefficient presentation has
been supplied. It does not construct that presentation from a reduced curve.
-/

@[expose] public section

open Set Metric Polynomial Filter
open scoped BigOperators Topology

namespace Ueda.Extension

noncomputable section

/-- Sum of norms of the first n coefficients; the leading coefficient is
excluded when n is the degree of a monic polynomial. -/
def lowerCoefficientMass {B : Type*} (c : B → ℕ → ℂ) : ℕ → B → ℝ
  | 0, _ => 0
  | n + 1, x => lowerCoefficientMass c n x + ‖c x n‖

theorem lowerCoefficientMass_eq_sum {B : Type*} (c : B → ℕ → ℂ)
    (n : ℕ) (x : B) :
    lowerCoefficientMass c n x = ∑ i ∈ Finset.range n, ‖c x i‖ := by
  induction n with
  | zero => simp [lowerCoefficientMass]
  | succ n ih => simp only [lowerCoefficientMass, Finset.sum_range_succ, ih]

theorem lowerCoefficientMass_nonneg {B : Type*} (c : B → ℕ → ℂ)
    (n : ℕ) (x : B) : 0 ≤ lowerCoefficientMass c n x := by
  rw [lowerCoefficientMass_eq_sum]
  exact Finset.sum_nonneg (fun i _ => norm_nonneg _)

/-- Only continuity of the finitely many relevant coefficients is used. -/
theorem continuousAt_lowerCoefficientMass {B : Type*} [TopologicalSpace B]
    (c : B → ℕ → ℂ) (n : ℕ) (x : B)
    (hc : ∀ i < n, ContinuousAt (fun z => c z i) x) :
    ContinuousAt (lowerCoefficientMass c n) x := by
  induction n with
  | zero => exact continuousAt_const
  | succ n ih =>
    exact (ih (fun i hi => hc i (by omega))).add (hc n (by omega)).norm

theorem lowerCoefficientMass_eq_zero {B : Type*} (c : B → ℕ → ℂ)
    (n : ℕ) (x : B) (hc : ∀ i < n, c x i = 0) :
    lowerCoefficientMass c n x = 0 := by
  rw [lowerCoefficientMass_eq_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [hc i (Finset.mem_range.mp hi), norm_zero]

/-- Evaluation of the actual recursive coefficientPolynomial. -/
theorem coefficientPolynomial_eval_sum {B : Type*} (c : B → ℕ → ℂ)
    (n : ℕ) (x : B) (y : ℂ) :
    (coefficientPolynomial c n x).eval y =
      ∑ i ∈ Finset.range n, c x i * y ^ i := by
  induction n with
  | zero => simp [coefficientPolynomial]
  | succ n ih =>
    simp only [coefficientPolynomial, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Finset.sum_range_succ, ih]

/-- Finite coefficient lists have the expected strict degree upper bound. -/
theorem coefficientPolynomial_degree_lt_length {B : Type*}
    (c : B → ℕ → ℂ) (n : ℕ) (x : B) :
    (coefficientPolynomial c n x).degree < (n : WithBot ℕ) := by
  induction n with
  | zero => simp [coefficientPolynomial]
  | succ n ih =>
    have hn : (n : WithBot ℕ) < ((n + 1 : ℕ) : WithBot ℕ) :=
      WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt
      (ih.trans hn) ((Polynomial.degree_C_mul_X_pow_le _ _).trans_lt hn))

/-- A leading coefficient equal to one supplies the exact degree, rather
than leaving it as an additional assumption on each fibre. -/
theorem coefficientPolynomial_natDegree_of_top_one {B : Type*}
    (c : B → ℕ → ℂ) (κ : ℕ) (x : B) (htop : c x κ = 1) :
    (coefficientPolynomial c (κ + 1) x).natDegree = κ := by
  have hlt : (coefficientPolynomial c κ x).degree < (X ^ κ : ℂ[X]).degree := by
    simpa only [Polynomial.degree_X_pow] using
      coefficientPolynomial_degree_lt_length c κ x
  have hp : coefficientPolynomial c (κ + 1) x =
      coefficientPolynomial c κ x + X ^ κ := by
    simp only [coefficientPolynomial, htop, map_one, one_mul]
  rw [hp, Polynomial.natDegree_add_eq_right_of_degree_lt hlt,
    Polynomial.natDegree_X_pow]

/-- This estimate does not require a positive degree or nonzero coefficients. -/
theorem norm_coefficientPolynomial_eval_le_mass_mul {B : Type*}
    (c : B → ℕ → ℂ) (n : ℕ) (x : B) (y : ℂ) (M : ℝ)
    (hM : ∀ i < n, ‖y‖ ^ i ≤ M) :
    ‖(coefficientPolynomial c n x).eval y‖ ≤ lowerCoefficientMass c n x * M := by
  rw [coefficientPolynomial_eval_sum, lowerCoefficientMass_eq_sum]
  calc
    ‖∑ i ∈ Finset.range n, c x i * y ^ i‖ ≤
        ∑ i ∈ Finset.range n, ‖c x i * y ^ i‖ := norm_sum_le _ _
    _ = ∑ i ∈ Finset.range n, ‖c x i‖ * ‖y‖ ^ i := by
      simp only [norm_mul, norm_pow]
    _ ≤ ∑ i ∈ Finset.range n, ‖c x i‖ * M := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hM i (Finset.mem_range.mp hi)) (norm_nonneg _)
    _ = (∑ i ∈ Finset.range n, ‖c x i‖) * M := (Finset.sum_mul _ _ _).symm

/-- A simple quantitative sufficient condition for every root to lie in
|y| < b. The cases |y| ≤ 1 and |y| ≥ 1 avoid any choice of roots. -/
theorem norm_root_lt_of_lowerCoefficientMass_lt {B : Type*}
    (c : B → ℕ → ℂ) (κ : ℕ) (x : B) (htop : c x κ = 1)
    (b : ℝ) (hb : 0 < b)
    (hmass : lowerCoefficientMass c κ x < min (b ^ κ) 1)
    (y : ℂ) (hy : (coefficientPolynomial c (κ + 1) x).eval y = 0) :
    ‖y‖ < b := by
  have hzero : (coefficientPolynomial c κ x).eval y + y ^ κ = 0 := by
    simpa only [coefficientPolynomial, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, htop, one_mul] using hy
  have heq : (coefficientPolynomial c κ x).eval y = -(y ^ κ) :=
    eq_neg_iff_add_eq_zero.mpr hzero
  have hn : ‖(coefficientPolynomial c κ x).eval y‖ = ‖y‖ ^ κ := by
    rw [heq, norm_neg, norm_pow]
  by_contra! hby
  rcases le_total ‖y‖ 1 with hy1 | h1y
  · have hbound := norm_coefficientPolynomial_eval_le_mass_mul c κ x y 1
      (fun i _ => pow_le_one₀ (norm_nonneg y) hy1)
    rw [hn, mul_one] at hbound
    have hpower : b ^ κ ≤ ‖y‖ ^ κ := pow_le_pow_left₀ hb.le hby κ
    exact (not_lt_of_ge (hpower.trans hbound)) (hmass.trans_le (min_le_left _ _))
  · have hbound := norm_coefficientPolynomial_eval_le_mass_mul c κ x y (‖y‖ ^ κ)
      (fun i hi => pow_le_pow_right₀ h1y hi.le)
    rw [hn] at hbound
    have hpositive : 0 < ‖y‖ ^ κ := pow_pos (hb.trans_le hby) _
    have hlt : lowerCoefficientMass c κ x * ‖y‖ ^ κ < ‖y‖ ^ κ := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right
        (hmass.trans_le (min_le_right _ _)) hpositive
    exact (not_lt_of_ge hbound) hlt

/-- Arbitrarily small prescribed vertical root bounds follow from continuous
lower coefficients vanishing at 0. The radius is chosen before a root or any
function to be extended; the leading coefficient only needs to be 1 at the
parameter under consideration. -/
theorem exists_root_containment_radius
    (c : ℂ → ℕ → ℂ) (κ : ℕ)
    (hc : ∀ i < κ, ContinuousAt (fun x => c x i) 0)
    (hc0 : ∀ i < κ, c 0 i = 0) (b : ℝ) (hb : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball (0 : ℂ) r, c x κ = 1 →
      ∀ y : ℂ, (coefficientPolynomial c (κ + 1) x).eval y = 0 → ‖y‖ < b := by
  have hmass0 : lowerCoefficientMass c κ 0 = 0 := lowerCoefficientMass_eq_zero c κ 0 hc0
  have hsmall : ∀ᶠ x in 𝓝 (0 : ℂ), lowerCoefficientMass c κ x < min (b ^ κ) 1 := by
    refine Filter.Tendsto.eventually
      (p := fun t : ℝ => t < min (b ^ κ) 1)
      (continuousAt_lowerCoefficientMass c κ 0 hc) (gt_mem_nhds ?_)
    rw [hmass0]
    exact lt_min (pow_pos hb _) zero_lt_one
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hsmall
  exact ⟨r, hr, fun x hx htop y hy =>
    norm_root_lt_of_lowerCoefficientMass_lt c κ x htop b hb (hball x hx) y hy⟩

end
end Ueda.Extension
