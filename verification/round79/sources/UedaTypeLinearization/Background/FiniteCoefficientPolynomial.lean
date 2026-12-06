module
public import UedaTypeLinearization.Background.AnalyticPolynomialFactorBridge

/-! A coefficient polynomial over any commutative ring, with exact functorial
transport to the existing complex coefficient family. -/
@[expose] public section
open Polynomial
namespace Ueda.Extension
noncomputable section

def finiteCoefficientPolynomial {R : Type*} [Semiring R] (a : ℕ → R) : ℕ → R[X]
  | 0 => 0
  | n + 1 => finiteCoefficientPolynomial a n + C (a n) * X ^ n

theorem finiteCoefficientPolynomial_map {R S : Type*} [Semiring R] [Semiring S]
    (a : ℕ → R) (n : ℕ) (φ : R →+* S) :
    (finiteCoefficientPolynomial a n).map φ = finiteCoefficientPolynomial (fun i => φ (a i)) n := by
  induction n with
  | zero => simp [finiteCoefficientPolynomial]
  | succ n ih => simp only [finiteCoefficientPolynomial, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, ih]

theorem finiteCoefficientPolynomial_congr {R : Type*} [Semiring R]
    (a b : ℕ → R) (n : ℕ) (h : ∀ i < n, a i = b i) :
    finiteCoefficientPolynomial a n = finiteCoefficientPolynomial b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finiteCoefficientPolynomial, finiteCoefficientPolynomial, h n (by omega),
      ih (fun i hi => h i (by omega))]

theorem finiteCoefficientPolynomial_degree_lt {R : Type*} [Semiring R]
    (a : ℕ → R) (n : ℕ) : (finiteCoefficientPolynomial a n).degree < (n : WithBot ℕ) := by
  induction n with
  | zero => simp [finiteCoefficientPolynomial]
  | succ n ih =>
    have hn : (n : WithBot ℕ) < ((n + 1 : ℕ) : WithBot ℕ) :=
      WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt
      (ih.trans hn) ((Polynomial.degree_C_mul_X_pow_le _ _).trans_lt hn))

theorem finiteCoefficientPolynomial_monic_degree {R : Type*} [Semiring R] [Nontrivial R]
    (a : ℕ → R) (k : ℕ) (h : a k = 1) :
    (finiteCoefficientPolynomial a (k + 1)).Monic ∧
      (finiteCoefficientPolynomial a (k + 1)).natDegree = k := by
  have he : finiteCoefficientPolynomial a (k + 1) = finiteCoefficientPolynomial a k + X ^ k := by
    simp only [finiteCoefficientPolynomial, h, map_one, one_mul]
  have hd : (finiteCoefficientPolynomial a k).degree < (X ^ k : R[X]).degree := by
    simpa only [Polynomial.degree_X_pow] using finiteCoefficientPolynomial_degree_lt a k
  rw [he]
  exact ⟨(monic_X_pow k).add_of_right hd,
    (Polynomial.natDegree_add_eq_right_of_degree_lt hd).trans (natDegree_X_pow k)⟩

theorem finiteCoefficientPolynomial_complex (c : ℂ → ℕ → ℂ) (n : ℕ) (x : ℂ) :
    finiteCoefficientPolynomial (c x) n = coefficientPolynomial c n x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finiteCoefficientPolynomial, coefficientPolynomial, ih]

end
end Ueda.Extension
