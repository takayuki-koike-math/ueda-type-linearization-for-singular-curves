module

public import UedaTypeLinearization.LocalExtension.WeierstrassRadii
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Analysis.Analytic.Constructions

/-!
# An analytic resultant and derived scalar Bezout certificates

Round10: new proof scripts, NOT COMPILED in the delivery environment.

The Sylvester sizes are FIXED at kappa and kappa-1, not chosen by the
pointwise degree. Hence the determinant is a finite polynomial in analytic
coefficient functions even through collisions. Mathlib's adjugate/Sylvester
identity supplies the auxiliary polynomials; they are NOT new inputs.

The nonzero-germ condition on this explicitly defined resultant still has to
come from reduced Weierstrass preparation. It is recorded openly; neither
preparation nor generic reducedness is claimed here. No new background axiom
or accepted background proposition is introduced.
-/

@[expose] public section

open Set Metric Polynomial Filter
open scoped BigOperators Topology Manifold ContDiff

namespace Ueda.Extension

noncomputable section

section AnalyticParameters

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Coefficients of the existing finite polynomial presentation are analytic.
The assertion includes indices beyond the length, where the coefficient is zero. -/
theorem analyticOnNhd_coefficientPolynomial_coeff {U : Set E}
    (c : E → ℕ → ℂ) (n : ℕ)
    (hc : ∀ i < n, AnalyticOnNhd ℂ (fun x => c x i) U) (j : ℕ) :
    AnalyticOnNhd ℂ (fun x => (coefficientPolynomial c n x).coeff j) U := by
  revert hc
  induction n with
  | zero =>
    intro _
    simpa only [coefficientPolynomial, Polynomial.coeff_zero] using
      (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  | succ n ih =>
    intro hc
    have hprev := ih (fun i hi => hc i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    have hterm := (hc n (Nat.lt_succ_self n)).mul
      (analyticOnNhd_const : AnalyticOnNhd ℂ
        (fun _ : E => (X ^ n : ℂ[X]).coeff j) U)
    simpa only [coefficientPolynomial, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, Pi.add_def, Pi.mul_def] using hprev.add hterm

/-- A finite determinant is analytic if its entries are analytic.
This is derived from the Leibniz formula, without adding a matrix-analyticity input. -/
theorem analyticOnNhd_matrixDet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Set E} (M : E → Matrix ι ι ℂ)
    (hM : ∀ i j, AnalyticOnNhd ℂ (fun x => M x i j) U) :
    AnalyticOnNhd ℂ (fun x => (M x).det) U := by
  classical
  have hterm (σ : Equiv.Perm ι) : AnalyticOnNhd ℂ
      (fun x => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M x (σ i) i) U := by
    exact analyticOnNhd_const.mul
      ((Finset.univ : Finset ι).analyticOnNhd_fun_prod (fun i _ => hM (σ i) i))
  simpa only [Matrix.det_apply'] using
    (Finset.univ : Finset (Equiv.Perm ι)).analyticOnNhd_fun_sum
      (fun σ _ => hterm σ)

/-- Fixed-size Sylvester entries are coefficients or zero, with no choice of roots. -/
theorem analyticOnNhd_sylvester_entry {U : Set E}
    (p q : E → ℂ[X]) (m n : ℕ)
    (hp : ∀ j, AnalyticOnNhd ℂ (fun x => (p x).coeff j) U)
    (hq : ∀ j, AnalyticOnNhd ℂ (fun x => (q x).coeff j) U)
    (i j : Fin (m + n)) :
    AnalyticOnNhd ℂ (fun x => Polynomial.sylvester (p x) (q x) m n i j) U := by
  induction j using Fin.addCases with
  | left j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hq _
    · exact analyticOnNhd_const
  | right j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hp _
    · exact analyticOnNhd_const

/-- Analyticity of a resultant with fixed degree bounds, including at collisions. -/
theorem analyticOnNhd_fixedResultant {U : Set E}
    (p q : E → ℂ[X]) (m n : ℕ)
    (hp : ∀ j, AnalyticOnNhd ℂ (fun x => (p x).coeff j) U)
    (hq : ∀ j, AnalyticOnNhd ℂ (fun x => (q x).coeff j) U) :
    AnalyticOnNhd ℂ (fun x => Polynomial.resultant (p x) (q x) m n) U := by
  exact analyticOnNhd_matrixDet
    (fun x => Polynomial.sylvester (p x) (q x) m n)
    (analyticOnNhd_sylvester_entry p q m n hp hq)

end AnalyticParameters

/-- The actual determinant Res(P_x,P'_x), with the prescribed fixed sizes.
For monic degree kappa this equals the usual resultant. It is not an opaque
predicate or an independently supplied analytic scalar function. -/
def coefficientResultant {B : Type*} (c : B → ℕ → ℂ) (κ : ℕ) (x : B) : ℂ :=
  Polynomial.resultant (coefficientPolynomial c (κ + 1) x)
    (coefficientPolynomial c (κ + 1) x).derivative κ (κ - 1)

/-- All analyticity hypotheses concern c, not the resultant being constructed. -/
theorem analyticOnNhd_coefficientResultant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (c : E → ℕ → ℂ) (κ : ℕ)
    (hc : ∀ i < κ + 1, AnalyticOnNhd ℂ (fun x => c x i) U) :
    AnalyticOnNhd ℂ (coefficientResultant c κ) U := by
  have hp := analyticOnNhd_coefficientPolynomial_coeff c (κ + 1) hc
  apply analyticOnNhd_fixedResultant _ _ κ (κ - 1) hp
  intro j
  simpa only [Polynomial.coeff_derivative, Nat.cast_add, Nat.cast_one, Pi.mul_def] using
    (hp (j + 1)).mul
      (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => ((j + 1 : ℕ) : ℂ)) U)

/-- With the actual monic degree, the fixed-size definition agrees with the
standard resultant whose optional size arguments are the actual degrees. -/
theorem coefficientResultant_eq_resultant {B : Type*}
    (c : B → ℕ → ℂ) (κ : ℕ) (x : B) (htop : c x κ = 1) :
    coefficientResultant c κ x =
      Polynomial.resultant (coefficientPolynomial c (κ + 1) x)
        (coefficientPolynomial c (κ + 1) x).derivative := by
  have hdeg := coefficientPolynomial_natDegree_of_top_one c κ x htop
  unfold coefficientResultant
  rw [Polynomial.natDegree_derivative, hdeg]

/-- The scalar Bezout certificate is obtained from mathlib's Sylvester
adjugate identity. Auxiliary polynomials and their bounds are outputs. -/
theorem exists_scalar_bezout_coefficientResultant {B : Type*}
    (c : B → ℕ → ℂ) (κ : ℕ) (hκ : 0 < κ) (x : B) (htop : c x κ = 1) :
    ∃ A B : ℂ[X], A.degree < ((κ - 1 : ℕ) : WithBot ℕ) ∧
      B.degree < (κ : WithBot ℕ) ∧
      A * coefficientPolynomial c (κ + 1) x +
        B * (coefficientPolynomial c (κ + 1) x).derivative =
          C (coefficientResultant c κ x) := by
  let p := coefficientPolynomial c (κ + 1) x
  have hdeg : p.natDegree = κ := coefficientPolynomial_natDegree_of_top_one c κ x htop
  have hderiv : p.derivative.natDegree ≤ κ - 1 := by
    simpa only [hdeg] using Polynomial.natDegree_derivative_le p
  obtain ⟨A, B, hA, hB, heq⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant p p.derivative hdeg.le hderiv
      (Or.inl (ne_of_gt hκ))
  refine ⟨A, B, hA, hB, ?_⟩
  calc
    A * p + B * p.derivative = p * A + p.derivative * B := by ring
    _ = C (coefficientResultant c κ x) := heq

/-- The nonzero resultant detects separability, but does not assert that it
is generically nonzero for an arbitrary coefficient family. -/
theorem coefficientResultant_ne_zero_iff_separable {B : Type*}
    (c : B → ℕ → ℂ) (κ : ℕ) (hκ : 0 < κ) (x : B) (htop : c x κ = 1) :
    coefficientResultant c κ x ≠ 0 ↔
      (coefficientPolynomial c (κ + 1) x).Separable := by
  constructor
  · intro hd
    obtain ⟨A, B, _, _, hAB⟩ := exists_scalar_bezout_coefficientResultant c κ hκ x htop
    exact separable_of_scalar_bezout _ A B _ hd hAB
  · intro hs
    rw [coefficientResultant_eq_resultant c κ x htop]
    exact Polynomial.resultant_ne_zero _ _ (by
      simpa only [Polynomial.separable_def] using hs)

/-- Choose certificates pointwise only where the monic condition holds.
No analytic dependence of A and B is needed or claimed by the radius theorem. -/
theorem exists_scalar_bezout_family_of_coefficients
    (c : ℂ → ℕ → ℂ) (κ : ℕ) (hκ : 0 < κ) (U : Set ℂ)
    (htop : ∀ x ∈ U, c x κ = 1) :
    ∃ A B : ℂ → ℂ[X], ∀ x ∈ U,
      A x * coefficientPolynomial c (κ + 1) x +
        B x * (coefficientPolynomial c (κ + 1) x).derivative =
          C (coefficientResultant c κ x) := by
  classical
  have hex : ∀ x : ℂ, ∃ A B : ℂ[X], x ∈ U →
      A * coefficientPolynomial c (κ + 1) x +
        B * (coefficientPolynomial c (κ + 1) x).derivative =
          C (coefficientResultant c κ x) := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨A, B, _, _, hAB⟩ :=
        exists_scalar_bezout_coefficientResultant c κ hκ x (htop x hx)
      exact ⟨A, B, fun _ => hAB⟩
    · exact ⟨0, 0, fun h => (hx h).elim⟩
  choose A B hAB using hex
  exact ⟨A, B, hAB⟩

/-- Existing radius selection, now with no separately supplied d, hd, A, B,
or Bezout identity. The single remaining geometric obligation is that the
EXPLICIT coefficient resultant is not the zero germ. -/
theorem exists_prepared_radius_of_resultant
    (c : ℂ → ℕ → ℂ) (κ : ℕ) (hκ : 0 < κ)
    (R : ℝ) (hR : 0 < R)
    (hc : ∀ i < κ + 1, AnalyticOnNhd ℂ (fun x => c x i) (ball 0 R))
    (htop : ∀ x ∈ ball (0 : ℂ) R, c x κ = 1)
    (hc0 : ∀ i < κ, c 0 i = 0)
    (hresultant : ¬ (∀ᶠ x in 𝓝 (0 : ℂ), coefficientResultant c κ x = 0))
    (b₀ : ℝ) (hb₀ : 0 < b₀) :
    ∃ aPlus : ℝ, 0 < aPlus ∧ aPlus < R ∧
      (∀ x ∈ closedBall (0 : ℂ) aPlus,
        (coefficientPolynomial c (κ + 1) x).natDegree = κ) ∧
      (∀ x ∈ closedBall (0 : ℂ) aPlus, x ≠ 0 →
        (coefficientPolynomial c (κ + 1) x).Separable) ∧
      (∀ x ∈ closedBall (0 : ℂ) aPlus, ∀ y,
        (coefficientPolynomial c (κ + 1) x).eval y = 0 → ‖y‖ < b₀) := by
  obtain ⟨A, B, hAB⟩ := exists_scalar_bezout_family_of_coefficients c κ hκ (ball 0 R) htop
  exact exists_prepared_coefficient_radius c κ R hR hc htop hc0
    (coefficientResultant c κ)
    (analyticOnNhd_coefficientResultant c κ hc 0 (mem_ball_self hR))
    hresultant A B hAB b₀ hb₀

end
end Ueda.Extension
