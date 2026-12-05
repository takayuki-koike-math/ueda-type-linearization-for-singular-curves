module

public import UedaTypeLinearization.LocalExtension.NewtonRemainder
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Hermite's polynomial kernel and a fixed-contour estimate

UNCOMPILED / opt-in Round5 module.

Unlike a quotient evaluated as `(Q(t)-Q(z))/(t-z)` at `t=z`, the kernel here
is a genuine polynomial in z, including at the diagonal. Its telescoping
formula gives the manuscript's normalized kernel on root-free contours.
The circle integral is represented by an actual degree-bounded polynomial.

Scope: the estimate uses a FIXED radius rho. Radius-independence, the limit
rho -> 1 used for the exact final constant in Lemma 2.1, equality with the
Newton construction, and joint analytic dependence on auxiliary parameters
are not asserted by this module.
-/

@[expose] public section

open Set Metric Polynomial
open scoped BigOperators

namespace Ueda.Extension

noncomputable section

/-- The polynomial quotient `(Q(t)-Q(z))/(t-z)`, with no division at the diagonal. -/
def hermiteKernelPolynomial (a : ℕ → ℂ) : ℕ → ℂ → ℂ[X]
  | 0, _ => 0
  | n + 1, t => (t - a n) • hermiteKernelPolynomial a n t + nodePolynomial a n

theorem hermiteKernelPolynomial_identity (a : ℕ → ℂ) (n : ℕ) (t z : ℂ) :
    (t - z) * (hermiteKernelPolynomial a n t).eval z =
      (nodePolynomial a n).eval t - (nodePolynomial a n).eval z := by
  induction n with
  | zero => simp [hermiteKernelPolynomial, nodePolynomial]
  | succ n ih =>
    simp only [hermiteKernelPolynomial, nodePolynomial, Polynomial.eval_add,
      Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    calc
      (t - z) * ((t - a n) * (hermiteKernelPolynomial a n t).eval z +
          (nodePolynomial a n).eval z) =
          (t - a n) * ((t - z) * (hermiteKernelPolynomial a n t).eval z) +
            (t - z) * (nodePolynomial a n).eval z := by ring
      _ = _ := by rw [ih]; ring

theorem hermiteKernelPolynomial_degree_lt (a : ℕ → ℂ) (n : ℕ) (t : ℂ) :
    (hermiteKernelPolynomial a n t).degree < (n : WithBot ℕ) := by
  induction n with
  | zero => simp [hermiteKernelPolynomial]
  | succ n ih =>
    have hn : (n : WithBot ℕ) < ((n + 1 : ℕ) : WithBot ℕ) := by
      exact_mod_cast Nat.lt_succ_self n
    exact (Polynomial.degree_add_le _ _).trans_lt
      (max_lt ((Polynomial.degree_smul_le _ _).trans_lt (ih.trans hn))
        (by simpa only [nodePolynomial_degree] using hn))

/-- Kernel normalized by Q(t), as in the manuscript's contour formula. -/
def normalizedHermiteKernel (a : ℕ → ℂ) (n : ℕ) (t z : ℂ) : ℂ :=
  (hermiteKernelPolynomial a n t).eval z / (nodePolynomial a n).eval t

theorem nodePolynomial_eval_ne_zero (a : ℕ → ℂ) (n : ℕ) (t : ℂ)
    (ha : ∀ j < n, t ≠ a j) : (nodePolynomial a n).eval t ≠ 0 := by
  revert ha
  induction n with
  | zero => intro _; simp [nodePolynomial]
  | succ n ih =>
    intro ha
    simpa only [nodePolynomial, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] using
      mul_ne_zero (ih (fun j hj => ha j (by omega))) (sub_ne_zero.mpr (ha n (by omega)))

/-- The telescoping identity of §2.1, with repeated nodes allowed. -/
theorem normalizedHermiteKernel_eq_sum (a : ℕ → ℂ) (n : ℕ) (t z : ℂ)
    (ha : ∀ j < n, t ≠ a j) :
    normalizedHermiteKernel a n t z =
      ∑ j ∈ Finset.range n, (nodePolynomial a j).eval z / (nodePolynomial a (j + 1)).eval t := by
  revert ha
  induction n with
  | zero => intro _; simp [normalizedHermiteKernel, hermiteKernelPolynomial, nodePolynomial]
  | succ n ih =>
    intro ha
    have ha' : ∀ j < n, t ≠ a j := fun j hj => ha j (by omega)
    have hQ := nodePolynomial_eval_ne_zero a n t ha'
    have ht : t - a n ≠ 0 := sub_ne_zero.mpr (ha n (by omega))
    rw [Finset.sum_range_succ, ← ih ha']
    simp only [normalizedHermiteKernel, hermiteKernelPolynomial, nodePolynomial,
      Polynomial.eval_add, Polynomial.eval_smul, smul_eq_mul,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    field_simp [hQ, ht]
    <;> ring

theorem norm_nodePolynomial_eval_le (a : ℕ → ℂ) (n : ℕ) (b b₀ : ℝ)
    (hb₀ : 0 ≤ b₀) (ha : ∀ j < n, ‖a j‖ ≤ b₀) (z : ℂ) (hz : ‖z‖ ≤ b) :
    ‖(nodePolynomial a n).eval z‖ ≤ (b + b₀) ^ n := by
  revert ha
  induction n with
  | zero => intro _; simp [nodePolynomial]
  | succ n ih =>
    intro ha
    simp only [nodePolynomial, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, norm_mul, pow_succ]
    exact mul_le_mul (ih (fun j hj => ha j (by omega)))
      ((norm_sub_le z (a n)).trans (add_le_add hz (ha n (by omega))))
      (norm_nonneg _) (pow_nonneg (add_nonneg ((norm_nonneg z).trans hz) hb₀) _)

theorem pow_le_norm_nodePolynomial_on_circle (a : ℕ → ℂ) (n : ℕ) (ρ θ : ℝ)
    (hθρ : θ < ρ) (ha : ∀ j < n, ‖a j‖ ≤ θ) (t : ℂ) (ht : ‖t‖ = ρ) :
    (ρ - θ) ^ n ≤ ‖(nodePolynomial a n).eval t‖ := by
  revert ha
  induction n with
  | zero => intro _; simp [nodePolynomial]
  | succ n ih =>
    intro ha
    have hn : ρ - θ ≤ ‖t - a n‖ := by
      have htri := norm_sub_norm_le t (a n)
      have han := ha n (by omega)
      rw [ht] at htri
      linarith
    simp only [nodePolynomial, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, norm_mul, pow_succ]
    exact mul_le_mul (ih (fun j hj => ha j (by omega))) hn
      (sub_pos.mpr hθρ).le (norm_nonneg _)

/-- Coefficient in the prefix-polynomial basis, defined by the actual circle integral. -/
def hermiteCoefficient (a : ℕ → ℂ) (ρ : ℝ) (f : ℂ → ℂ) (j : ℕ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    ∮ t in C(0, ρ), f t / (nodePolynomial a (j + 1)).eval t

/-- The actual polynomial obtained by integrating the telescoping kernel. -/
def hermitePolynomial (a : ℕ → ℂ) (n : ℕ) (ρ : ℝ) (f : ℂ → ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range n, hermiteCoefficient a ρ f j • nodePolynomial a j

theorem hermitePolynomial_degree_lt (a : ℕ → ℂ) (n : ℕ) (ρ : ℝ) (f : ℂ → ℂ) :
    (hermitePolynomial a n ρ f).degree < (n : WithBot ℕ) := by
  unfold hermitePolynomial
  apply (Polynomial.degree_sum_le _ _).trans_lt
  apply (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr
  intro j hj
  exact (Polynomial.degree_smul_le _ _).trans_lt (by
    rw [nodePolynomial_degree]
    exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj))

/-- The geometric bound for a single contour coefficient. -/
theorem norm_hermiteCoefficient_le (a : ℕ → ℂ) (ρ θ M : ℝ)
    (hθ : 0 ≤ θ) (hθρ : θ < ρ) (hM : 0 ≤ M)
    (f : ℂ → ℂ) (hf : ∀ t, ‖t‖ = ρ → ‖f t‖ ≤ M) (j : ℕ)
    (ha : ∀ k < j + 1, ‖a k‖ ≤ θ) :
    ‖hermiteCoefficient a ρ f j‖ ≤ ρ * (M / (ρ - θ) ^ (j + 1)) := by
  apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (hθ.trans_lt hθρ).le
  intro t ht
  have htρ : ‖t‖ = ρ := by simpa only [mem_sphere, dist_zero_right] using ht
  have hden := pow_le_norm_nodePolynomial_on_circle a (j + 1) ρ θ hθρ ha t htρ
  have hdenpos : 0 < (ρ - θ) ^ (j + 1) := pow_pos (sub_pos.mpr hθρ) _
  rw [norm_div]
  exact (div_le_div_of_nonneg_right (hf t htρ) (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left hM hdenpos hden)

/-- Fixed-radius version of the Hermite estimate. It is not the rho -> 1
limit estimate of Lemma 2.1, which is recorded separately as remaining work. -/
theorem norm_hermitePolynomial_eval_le (a : ℕ → ℂ) (n : ℕ)
    (ρ θ b M : ℝ) (hθ : 0 ≤ θ) (hθρ : θ < ρ) (hM : 0 ≤ M)
    (ha : ∀ j < n, ‖a j‖ ≤ θ) (f : ℂ → ℂ)
    (hf : ∀ t, ‖t‖ = ρ → ‖f t‖ ≤ M) (z : ℂ) (hz : ‖z‖ ≤ b) :
    ‖(hermitePolynomial a n ρ f).eval z‖ ≤
      (∑ j ∈ Finset.range n, ρ * (b + θ) ^ j / (ρ - θ) ^ (j + 1)) * M := by
  rw [hermitePolynomial, Polynomial.eval_finsetSum]
  calc
    ‖∑ j ∈ Finset.range n, (hermiteCoefficient a ρ f j • nodePolynomial a j).eval z‖ ≤
        ∑ j ∈ Finset.range n, ‖(hermiteCoefficient a ρ f j • nodePolynomial a j).eval z‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range n, (ρ * (b + θ) ^ j / (ρ - θ) ^ (j + 1)) * M := by
      apply Finset.sum_le_sum
      intro j hj
      have hjn := Finset.mem_range.mp hj
      have hcoef := norm_hermiteCoefficient_le a ρ θ M hθ hθρ hM f hf j
        (fun k hk => ha k (by omega))
      have hpoly := norm_nodePolynomial_eval_le a j b θ hθ
        (fun k hk => ha k (by omega)) z hz
      simp only [Polynomial.eval_smul, smul_eq_mul, norm_mul]
      calc
        ‖hermiteCoefficient a ρ f j‖ * ‖(nodePolynomial a j).eval z‖ ≤
            (ρ * (M / (ρ - θ) ^ (j + 1))) * (b + θ) ^ j :=
          mul_le_mul hcoef hpoly (norm_nonneg _)
            ((norm_nonneg (hermiteCoefficient a ρ f j)).trans hcoef)
        _ = _ := by ring
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- Identification with the manuscript's normalized contour integral, at a
fixed root-free circle. The integrand's kernel is polynomial at t=z. -/
theorem hermitePolynomial_eval_eq_integral (a : ℕ → ℂ) (n : ℕ) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (f : ℂ → ℂ) (hf : ContinuousOn f (sphere 0 ρ))
    (ha : ∀ t ∈ sphere (0 : ℂ) ρ, ∀ j < n, t ≠ a j) (z : ℂ) :
    (hermitePolynomial a n ρ f).eval z =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ∮ t in C(0, ρ), f t * normalizedHermiteKernel a n t z := by
  have hci : ∀ j ∈ Finset.range n,
      CircleIntegrable (fun t => (nodePolynomial a j).eval z *
        (f t / (nodePolynomial a (j + 1)).eval t)) 0 ρ := by
    intro j hj
    apply ContinuousOn.circleIntegrable hρ
    apply continuousOn_const.mul
    apply hf.div (nodePolynomial a (j + 1)).continuous.continuousOn
    intro t ht
    exact nodePolynomial_eval_ne_zero a (j + 1) t
      (fun k hk => ha t ht k (by have := Finset.mem_range.mp hj; omega))
  have hformula : (∮ t in C(0, ρ), f t * normalizedHermiteKernel a n t z) =
      ∑ j ∈ Finset.range n, (nodePolynomial a j).eval z *
        ∮ t in C(0, ρ), f t / (nodePolynomial a (j + 1)).eval t := by
    calc
      _ = ∮ t in C(0, ρ), ∑ j ∈ Finset.range n,
          (nodePolynomial a j).eval z * (f t / (nodePolynomial a (j + 1)).eval t) := by
        apply circleIntegral.integral_congr hρ
        intro t ht
        change f t * normalizedHermiteKernel a n t z =
          ∑ j ∈ Finset.range n, (nodePolynomial a j).eval z *
            (f t / (nodePolynomial a (j + 1)).eval t)
        rw [normalizedHermiteKernel_eq_sum a n t z (ha t ht), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [circleIntegral.integral_fun_sum hci]
        simp only [circleIntegral.integral_const_mul]
  rw [hformula, hermitePolynomial, Polynomial.eval_finsetSum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Polynomial.eval_smul, hermiteCoefficient, smul_eq_mul]
  ring

/-- Additivity of the actual contour coefficients, not an input axiom. -/
theorem hermiteCoefficient_add (a : ℕ → ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (f g : ℂ → ℂ) (hf : ContinuousOn f (sphere 0 ρ))
    (hg : ContinuousOn g (sphere 0 ρ)) (j : ℕ)
    (ha : ∀ t ∈ sphere (0 : ℂ) ρ, ∀ k < j + 1, t ≠ a k) :
    hermiteCoefficient a ρ (fun z => f z + g z) j =
      hermiteCoefficient a ρ f j + hermiteCoefficient a ρ g j := by
  have hci (v : ℂ → ℂ) (hv : ContinuousOn v (sphere 0 ρ)) :
      CircleIntegrable (fun t => v t / (nodePolynomial a (j + 1)).eval t) 0 ρ := by
    apply ContinuousOn.circleIntegrable hρ
    apply hv.div (nodePolynomial a (j + 1)).continuous.continuousOn
    intro t ht
    exact nodePolynomial_eval_ne_zero a (j + 1) t (ha t ht)
  simp only [hermiteCoefficient, add_div]
  rw [circleIntegral.integral_add (hci f hf) (hci g hg), smul_add]

theorem hermiteCoefficient_const_mul (a : ℕ → ℂ) (ρ : ℝ)
    (f : ℂ → ℂ) (j : ℕ) (c : ℂ) :
    hermiteCoefficient a ρ (fun z => c * f z) j = c * hermiteCoefficient a ρ f j := by
  simp only [hermiteCoefficient, mul_div_assoc, circleIntegral.integral_const_mul,
    smul_eq_mul]
  ring

/-- Linearity of the degree-bounded polynomial defined by a fixed contour. -/
theorem hermitePolynomial_add (a : ℕ → ℂ) (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (f g : ℂ → ℂ) (hf : ContinuousOn f (sphere 0 ρ))
    (hg : ContinuousOn g (sphere 0 ρ))
    (ha : ∀ t ∈ sphere (0 : ℂ) ρ, ∀ j < n, t ≠ a j) :
    hermitePolynomial a n ρ (fun z => f z + g z) =
      hermitePolynomial a n ρ f + hermitePolynomial a n ρ g := by
  unfold hermitePolynomial
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hermiteCoefficient_add a ρ hρ f g hf hg j
    (fun t ht k hk => ha t ht k (by have := Finset.mem_range.mp hj; omega)), add_smul]

theorem hermitePolynomial_const_mul (a : ℕ → ℂ) (n : ℕ) (ρ : ℝ)
    (f : ℂ → ℂ) (c : ℂ) :
    hermitePolynomial a n ρ (fun z => c * f z) = c • hermitePolynomial a n ρ f := by
  simp only [hermitePolynomial, hermiteCoefficient_const_mul, Finset.smul_sum, mul_smul]

end
end Ueda.Extension
