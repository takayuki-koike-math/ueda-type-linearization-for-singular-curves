module

public import UedaTypeLinearization.LocalExtension.LagrangeBounds
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# A constructive one-variable holomorphic remainder, including repeated nodes

UNCOMPILED / opt-in Round5 module.

This is an explicitly alternative construction to the contour construction in
manuscript Lemma 2.1: successive analytic divided differences (`dslope`).
It constructs a polynomial of degree < n and an analytic quotient, even if the
nodes repeat. It does NOT establish analytic parameter dependence when the
nodes themselves vary/collide, and is NOT a substitute for that part of §4.
No existence, divisibility, linearity, or separation estimate is assumed.
-/

@[expose] public section

open Polynomial Set
open scoped BigOperators

namespace Ueda.Extension

noncomputable section

/-- The monic polynomial with the first `n` nodes, counted with multiplicity. -/
def nodePolynomial (a : ℕ → ℂ) : ℕ → ℂ[X]
  | 0 => 1
  | n + 1 => nodePolynomial a n * (X - C (a n))

/-- Successive divided differences, filled analytically at their base points. -/
def newtonQuotient (a : ℕ → ℂ) : ℕ → (ℂ → ℂ) → (ℂ → ℂ)
  | 0, f => f
  | n + 1, f => dslope (newtonQuotient a n f) (a n)

/-- The actual polynomial, not a record postulating its properties. -/
def newtonRemainder (a : ℕ → ℂ) : ℕ → (ℂ → ℂ) → ℂ[X]
  | 0, _ => 0
  | n + 1, f => newtonRemainder a n f +
      newtonQuotient a n f (a n) • nodePolynomial a n

@[simp] theorem nodePolynomial_degree (a : ℕ → ℂ) (n : ℕ) :
    (nodePolynomial a n).degree = (n : WithBot ℕ) := by
  induction n with
  | zero => simp [nodePolynomial]
  | succ n ih =>
    simp only [nodePolynomial, Polynomial.degree_mul,
      Polynomial.degree_X_sub_C, ih]
    norm_cast

/-- A degree statement using `degree`, so that the zero polynomial is covered. -/
theorem newtonRemainder_degree_lt (a : ℕ → ℂ) (n : ℕ) (f : ℂ → ℂ) :
    (newtonRemainder a n f).degree < (n : WithBot ℕ) := by
  induction n with
  | zero => simp [newtonRemainder]
  | succ n ih =>
    have hn : (n : WithBot ℕ) < ((n + 1 : ℕ) : WithBot ℕ) := by
      exact_mod_cast Nat.lt_succ_self n
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt
      (ih.trans hn)
      ((Polynomial.degree_smul_le _ _).trans_lt
        (by simpa only [nodePolynomial_degree] using hn)))

/-- Exact division identity. Analyticity is proved separately, not assumed here. -/
theorem newton_division_identity (a : ℕ → ℂ) (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    f z - (newtonRemainder a n f).eval z =
      (nodePolynomial a n).eval z * newtonQuotient a n f z := by
  induction n with
  | zero => simp [newtonRemainder, nodePolynomial, newtonQuotient]
  | succ n ih =>
    have hstep : (z - a n) * newtonQuotient a (n + 1) f z =
        newtonQuotient a n f z - newtonQuotient a n f (a n) := by
      simpa only [newtonQuotient, smul_eq_mul] using
        sub_smul_dslope (newtonQuotient a n f) (a n) z
    simp only [newtonRemainder, nodePolynomial, Polynomial.eval_add,
      Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    calc
      f z - ((newtonRemainder a n f).eval z +
          newtonQuotient a n f (a n) * (nodePolynomial a n).eval z) =
          (f z - (newtonRemainder a n f).eval z) -
            (nodePolynomial a n).eval z * newtonQuotient a n f (a n) := by ring
      _ = (nodePolynomial a n).eval z *
          (newtonQuotient a n f z - newtonQuotient a n f (a n)) := by rw [ih]; ring
      _ = _ := by rw [← hstep]; ring

/-- Analytic divisibility, including all multiplicities of repeated nodes. -/
theorem analyticOnNhd_newtonQuotient {U : Set ℂ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (a : ℕ → ℂ) (n : ℕ) :
    AnalyticOnNhd ℂ (newtonQuotient a n f) U := by
  induction n with
  | zero => exact hf
  | succ n ih => exact ih.dslope (a n)

@[simp] theorem nodePolynomial_eval_node (a : ℕ → ℂ) {n k : ℕ} (hk : k < n) :
    (nodePolynomial a n).eval (a k) = 0 := by
  revert hk
  induction n with
  | zero => intro hk; omega
  | succ n ih =>
    intro hk
    by_cases hkn : k = n
    · subst k
      simp [nodePolynomial]
    · have hk' : k < n := by omega
      simp only [nodePolynomial, Polynomial.eval_mul, ih hk', zero_mul]

/-- Agreement at every node; no distinctness hypothesis. -/
theorem newtonRemainder_eval_node (a : ℕ → ℂ) {n k : ℕ} (hk : k < n)
    (f : ℂ → ℂ) :
    (newtonRemainder a n f).eval (a k) = f (a k) := by
  have h := newton_division_identity a n f (a k)
  rw [nodePolynomial_eval_node a hk, zero_mul] at h
  exact (sub_eq_zero.mp h).symm

/-- Holomorphic remainder existence with explicit witnesses. -/
theorem exists_analytic_remainder (a : ℕ → ℂ) (n : ℕ) {U : Set ℂ}
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∃ (R : ℂ[X]) (g : ℂ → ℂ), R.degree < (n : WithBot ℕ) ∧
      AnalyticOnNhd ℂ g U ∧
      ∀ z, f z - R.eval z = (nodePolynomial a n).eval z * g z :=
  ⟨newtonRemainder a n f, newtonQuotient a n f,
    newtonRemainder_degree_lt a n f, analyticOnNhd_newtonQuotient hf a n,
    newton_division_identity a n f⟩

/-- Divided differences are additive at differentiable base points. -/
theorem dslope_add_of_differentiableAt {f g : ℂ → ℂ} {a : ℂ}
    (hf : DifferentiableAt ℂ f a) (hg : DifferentiableAt ℂ g a) :
    dslope (fun z => f z + g z) a = fun z => dslope f a z + dslope g a z := by
  funext z
  by_cases hz : z = a
  · subst z
    simp only [dslope_same]
    simpa only [Pi.add_def] using (hf.hasDerivAt.add hg.hasDerivAt).deriv
  · simp only [dslope_of_ne _ hz, slope, vsub_eq_sub, smul_eq_mul]
    ring

/-- Complex scalar multiplication for the actual divided difference. -/
theorem dslope_const_mul_of_differentiableAt {f : ℂ → ℂ} {a : ℂ}
    (hf : DifferentiableAt ℂ f a) (c : ℂ) :
    dslope (fun z => c * f z) a = fun z => c * dslope f a z := by
  funext z
  by_cases hz : z = a
  · subst z
    simp only [dslope_same]
    exact (hf.hasDerivAt.const_mul c).deriv
  · simp only [dslope_of_ne _ hz, slope, vsub_eq_sub, smul_eq_mul]
    ring

theorem newtonQuotient_add {U : Set ℂ} {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (a : ℕ → ℂ) (n : ℕ) (ha : ∀ k < n, a k ∈ U) :
    newtonQuotient a n (fun z => f z + g z) =
      fun z => newtonQuotient a n f z + newtonQuotient a n g z := by
  revert ha
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ha
    have ha' : ∀ k < n, a k ∈ U := fun k hk => ha k (by omega)
    change dslope (newtonQuotient a n (fun z => f z + g z)) (a n) = _
    rw [ih ha']
    exact dslope_add_of_differentiableAt
      ((analyticOnNhd_newtonQuotient hf a n) (a n) (ha n (by omega))).differentiableAt
      ((analyticOnNhd_newtonQuotient hg a n) (a n) (ha n (by omega))).differentiableAt

theorem newtonQuotient_const_mul {U : Set ℂ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (a : ℕ → ℂ) (n : ℕ)
    (ha : ∀ k < n, a k ∈ U) (c : ℂ) :
    newtonQuotient a n (fun z => c * f z) =
      fun z => c * newtonQuotient a n f z := by
  revert ha
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ha
    have ha' : ∀ k < n, a k ∈ U := fun k hk => ha k (by omega)
    change dslope (newtonQuotient a n (fun z => c * f z)) (a n) = _
    rw [ih ha']
    exact dslope_const_mul_of_differentiableAt
      (((analyticOnNhd_newtonQuotient hf a n) (a n) (ha n (by omega))).differentiableAt) c

theorem newtonRemainder_add {U : Set ℂ} {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (a : ℕ → ℂ) (n : ℕ) (ha : ∀ k < n, a k ∈ U) :
    newtonRemainder a n (fun z => f z + g z) =
      newtonRemainder a n f + newtonRemainder a n g := by
  revert ha
  induction n with
  | zero => intro _; simp [newtonRemainder]
  | succ n ih =>
    intro ha
    have ha' : ∀ k < n, a k ∈ U := fun k hk => ha k (by omega)
    simp only [newtonRemainder, ih ha', newtonQuotient_add hf hg a n ha', add_smul]
    abel

theorem newtonRemainder_const_mul {U : Set ℂ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (a : ℕ → ℂ) (n : ℕ)
    (ha : ∀ k < n, a k ∈ U) (c : ℂ) :
    newtonRemainder a n (fun z => c * f z) = c • newtonRemainder a n f := by
  revert ha
  induction n with
  | zero => intro _; simp [newtonRemainder]
  | succ n ih =>
    intro ha
    have ha' : ∀ k < n, a k ∈ U := fun k hk => ha k (by omega)
    simp only [newtonRemainder, ih ha', newtonQuotient_const_mul hf a n ha',
      smul_add, mul_smul]

/-- In the separated case the construction is the usual interpolation polynomial. -/
theorem newtonRemainder_eq_lagrange (a : ℕ → ℂ) (n : ℕ) (f : ℂ → ℂ)
    (ha : Set.InjOn a (Finset.range n : Set ℕ)) :
    newtonRemainder a n f = Lagrange.interpolate (Finset.range n) a (fun k => f (a k)) := by
  apply Lagrange.eq_interpolate_of_eval_eq _ ha
  · simpa only [Finset.card_range] using newtonRemainder_degree_lt a n f
  · intro k hk
    exact newtonRemainder_eval_node a (Finset.mem_range.mp hk) f

end
end Ueda.Extension
