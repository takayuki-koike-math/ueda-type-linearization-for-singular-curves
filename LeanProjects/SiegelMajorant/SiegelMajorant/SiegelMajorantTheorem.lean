module

public import SiegelMajorant.ComplexFormalEquation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# The Siegel–majorant theorem: complex solutions and the final statement

Koike, lecture notes v1.2, Theorem II.1.1 and Remark II.1.2, pp. 207–208.
A normalized complex solution with real parameters is uniquely determined
by the same recurrence as the already constructed real solution.
We embed that solution coefficientwise and transfer absolute convergence.
-/

open scoped BigOperators

namespace SiegelMajorant

private theorem final_complex_vertex_congr (f g : ℕ → ℂ) (xs : List ℕ)
    (h : ∀ j ∈ xs, f j = g j) : complexVertexProduct f xs = complexVertexProduct g xs := by
  induction xs with
  | nil => simp [complexVertexProduct]
  | cons a xs ih =>
    simp only [complexVertexProduct]
    rw [h a (by simp), ih (fun j hj => h j (List.mem_cons_of_mem a hj))]

/-- The complex weighted composition sum depends only on earlier coefficients. -/
public theorem complexWeightedCoefficientSum_congr (R M : ℂ) (f g : ℕ → ℂ) (k : ℕ)
    (h : ∀ j < k, f j = g j) :
    complexWeightedCoefficientSum R M f k = complexWeightedCoefficientSum R M g k := by
  simp only [complexWeightedCoefficientSum]
  apply Finset.sum_congr rfl
  intro xs hx
  rw [final_complex_vertex_congr f g xs
    (fun j hj => h j (coefficient_part_lt k xs hx j hj).2)]

/-- Real-to-complex embedding preserves the product of coefficients. -/
public theorem complexVertexProduct_ofReal (f : ℕ → ℝ) (xs : List ℕ) :
    complexVertexProduct (fun j => (f j : ℂ)) xs = (vertexProduct f xs : ℂ) := by
  induction xs with
  | nil => simp [complexVertexProduct, vertexProduct]
  | cons a xs ih =>
    simp only [complexVertexProduct, vertexProduct, Complex.ofReal_mul, ih]

/-- The recurrence commutes with the real-to-complex embedding. -/
public theorem complexWeightedCoefficientSum_ofReal (R M : ℝ) (f : ℕ → ℝ) (k : ℕ) :
    complexWeightedCoefficientSum (R : ℂ) (M : ℂ) (fun j => (f j : ℂ)) k =
      (weightedCoefficientSum R M f k : ℂ) := by
  classical
  unfold complexWeightedCoefficientSum weightedCoefficientSum
  calc
    _ = ∑ xs ∈ coefficientPartitions k,
        ((R * M ^ (xs.length - 2) * vertexProduct f xs : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl
      intro xs hx
      simp only [complexVertexProduct_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
    _ = _ := by
      symm
      simpa only [Complex.ofRealHom_eq_coe] using
        (map_sum Complex.ofRealHom
          (fun xs : List ℕ => R * M ^ (xs.length - 2) * vertexProduct f xs)
          (coefficientPartitions k))

/-- The complex solution, obtained by embedding the constructed real coefficients. -/
public noncomputable def complexMajorantSolution (e : ℕ → ℝ) (R M : ℝ) : PowerSeries ℂ :=
  PowerSeries.mk (fun j => (majorantSolutionSequence e R M j : ℂ))

public theorem complexMajorantSolution_coeff (e : ℕ → ℝ) (R M : ℝ) (n : ℕ) :
    PowerSeries.coeff n (complexMajorantSolution e R M) =
      (majorantSolutionSequence e R M n : ℂ) := by
  simp only [complexMajorantSolution, PowerSeries.coeff_mk]

/-- The embedded sequence satisfies the complex recurrence. -/
public theorem complexMajorantSolution_recurrence (e : ℕ → ℝ) (R M : ℝ)
    (he : ∀ j : ℕ, 0 < j → 0 < e j) (n : ℕ) (hn : 2 ≤ n) :
    (e (n - 1) : ℂ) * (majorantSolutionSequence e R M n : ℂ) =
      complexWeightedCoefficientSum (R : ℂ) (M : ℂ)
        (fun j => (majorantSolutionSequence e R M j : ℂ)) n := by
  rw [complexWeightedCoefficientSum_ofReal, ← Complex.ofReal_mul]
  exact congrArg (fun x : ℝ => (x : ℂ)) (majorantSolutionSequence_eq e R M he n hn)

/-- Every complex sequence satisfying the normalized recurrence equals the real one. -/
public theorem complexMajorantSequence_unique (e : ℕ → ℝ) (R M : ℝ) (a : ℕ → ℂ)
    (he : ∀ j : ℕ, 0 < j → 0 < e j) (ha0 : a 0 = 0) (ha1 : a 1 = 1)
    (ha : ∀ n : ℕ, 2 ≤ n → (e (n - 1) : ℂ) * a n =
      complexWeightedCoefficientSum (R : ℂ) (M : ℂ) a n) (k : ℕ) :
    a k = (majorantSolutionSequence e R M k : ℂ) := by
  refine Nat.lt_wfRel.wf.induction
    (C := fun n : ℕ => a n = (majorantSolutionSequence e R M n : ℂ)) k (fun n ih => ?_)
  by_cases hn0 : n = 0
  · subst n
    simp only [ha0, majorantSolutionSequence_zero, Complex.ofReal_zero]
  · by_cases hn1 : n = 1
    · subst n
      simp only [ha1, majorantSolutionSequence_one, Complex.ofReal_one]
    · have hn2 : 2 ≤ n := by omega
      have hreal : e (n - 1) ≠ 0 := (he _ (by omega)).ne'
      have hne : (e (n - 1) : ℂ) ≠ 0 := by
        intro hz
        apply hreal
        simpa using congrArg Complex.re hz
      have hsum := complexWeightedCoefficientSum_congr (R : ℂ) (M : ℂ) a
        (fun j => (majorantSolutionSequence e R M j : ℂ)) n (fun j hj => ih j hj)
      have hm : (e (n - 1) : ℂ) * a n =
          (e (n - 1) : ℂ) * (majorantSolutionSequence e R M n : ℂ) := by
        calc
          _ = complexWeightedCoefficientSum (R : ℂ) (M : ℂ) a n := ha n hn2
          _ = complexWeightedCoefficientSum (R : ℂ) (M : ℂ)
              (fun j => (majorantSolutionSequence e R M j : ℂ)) n := hsum
          _ = _ := (complexMajorantSolution_recurrence e R M he n hn2).symm
      calc
        a n = ((e (n - 1) : ℂ) * (majorantSolutionSequence e R M n : ℂ)) /
            (e (n - 1) : ℂ) := by
          apply (eq_div_iff hne).mpr
          rw [mul_comm (a n) (e (n - 1) : ℂ)]
          exact hm
        _ = (majorantSolutionSequence e R M n : ℂ) := by
          symm
          apply (eq_div_iff hne).mpr
          exact mul_comm _ _

/-- The constructed complex series has initial terms 0 and 1 and solves (59). -/
public theorem complexMajorantSolution_spec (e : ℕ → ℝ) (R M : ℝ)
    (he : ∀ j : ℕ, 0 < j → 0 < e j) :
    PowerSeries.coeff 0 (complexMajorantSolution e R M) = 0 ∧
    PowerSeries.coeff 1 (complexMajorantSolution e R M) = 1 ∧
    complexFormalMajorantLHS (fun j => (e j : ℂ)) (complexMajorantSolution e R M) =
      PowerSeries.C (R : ℂ) * ((complexMajorantSolution e R M) ^ 2 *
        (1 - PowerSeries.C (M : ℂ) * complexMajorantSolution e R M)⁻¹) := by
  have h0 : PowerSeries.coeff 0 (complexMajorantSolution e R M) = 0 := by
    simp only [complexMajorantSolution_coeff, majorantSolutionSequence_zero, Complex.ofReal_zero]
  have h1 : PowerSeries.coeff 1 (complexMajorantSolution e R M) = 1 := by
    simp only [complexMajorantSolution_coeff, majorantSolutionSequence_one, Complex.ofReal_one]
  refine ⟨h0, h1, ?_⟩
  apply (complex_formal_equation_iff_recurrence (fun j => (e j : ℂ))
    (R : ℂ) (M : ℂ) _ h0).mpr
  intro n hn
  simp only [complexMajorantSolution_coeff]
  exact complexMajorantSolution_recurrence e R M he n hn

/-- Every normalized complex formal solution is the constructed series. -/
public theorem complexMajorantSolution_unique (e : ℕ → ℝ) (R M : ℝ)
    (he : ∀ j : ℕ, 0 < j → 0 < e j) (A : PowerSeries ℂ)
    (h0 : PowerSeries.coeff 0 A = 0) (h1 : PowerSeries.coeff 1 A = 1)
    (hA : complexFormalMajorantLHS (fun j => (e j : ℂ)) A =
      PowerSeries.C (R : ℂ) * (A ^ 2 * (1 - PowerSeries.C (M : ℂ) * A)⁻¹)) :
    A = complexMajorantSolution e R M := by
  have ha := (complex_formal_equation_iff_recurrence (fun j => (e j : ℂ))
    (R : ℂ) (M : ℂ) A h0).mp hA
  apply PowerSeries.ext
  intro n
  rw [complexMajorantSolution_coeff]
  exact complexMajorantSequence_unique e R M (fun j => PowerSeries.coeff j A) he h0 h1 ha n

/-- Remark II.1.2: existence and uniqueness, even among complex formal solutions. -/
public theorem complexMajorantSolution_exists_unique (e : ℕ → ℝ) (R M : ℝ)
    (he : ∀ j : ℕ, 0 < j → 0 < e j) :
    ∃! A : PowerSeries ℂ,
      PowerSeries.coeff 0 A = 0 ∧ PowerSeries.coeff 1 A = 1 ∧
      complexFormalMajorantLHS (fun j => (e j : ℂ)) A =
        PowerSeries.C (R : ℂ) * (A ^ 2 * (1 - PowerSeries.C (M : ℂ) * A)⁻¹) := by
  refine ⟨complexMajorantSolution e R M, complexMajorantSolution_spec e R M he, ?_⟩
  intro A hA
  exact complexMajorantSolution_unique e R M he A hA.1 hA.2.1 hA.2.2

/-- Theorem II.1.1: a normalized complex formal solution has positive radius
of convergence, expressed as absolute summability at some positive radius. -/
public theorem theorem_II_1_1 (e : ℕ → ℝ) (α R M : ℝ)
    (he : ∀ j : ℕ, 0 < j → 0 < e j)
    (hlower : ∀ j : ℕ, 0 < j → (2 * (j : ℝ)) ^ (-α) ≤ e j)
    (hsub : ∀ p q : ℕ, q < p → 0 < q → e (p - q) ≤ e p + e q)
    (hα : 0 < α) (hR : 0 < R) (hM : 0 < M)
    (A : PowerSeries ℂ) (h0 : PowerSeries.coeff 0 A = 0)
    (h1 : PowerSeries.coeff 1 A = 1)
    (hA : complexFormalMajorantLHS (fun j => (e j : ℂ)) A =
      PowerSeries.C (R : ℂ) * (A ^ 2 * (1 - PowerSeries.C (M : ℂ) * A)⁻¹)) :
    ∃ ρ : ℝ, 0 < ρ ∧ Summable (fun n : ℕ => ‖PowerSeries.coeff n A‖ * ρ ^ n) := by
  rw [complexMajorantSolution_unique e R M he A h0 h1 hA]
  obtain ⟨ρ, hρ, hs⟩ := formalMajorantSolution_summable e α R M he hlower hsub hα hR hM
  refine ⟨ρ, hρ, ?_⟩
  simpa only [formalMajorantSolution_coeff, complexMajorantSolution_coeff, Complex.norm_real,
    Real.norm_eq_abs] using hs

/-- Combined existence, convergence and uniqueness (Theorem II.1.1 and Remark II.1.2).
Uniqueness is among all normalized formal solutions, not just convergent ones. -/
public theorem theorem_II_1_1_exists (e : ℕ → ℝ) (α R M : ℝ)
    (he : ∀ j : ℕ, 0 < j → 0 < e j)
    (hlower : ∀ j : ℕ, 0 < j → (2 * (j : ℝ)) ^ (-α) ≤ e j)
    (hsub : ∀ p q : ℕ, q < p → 0 < q → e (p - q) ≤ e p + e q)
    (hα : 0 < α) (hR : 0 < R) (hM : 0 < M) :
    ∃ A : PowerSeries ℂ,
      PowerSeries.coeff 0 A = 0 ∧ PowerSeries.coeff 1 A = 1 ∧
      complexFormalMajorantLHS (fun j => (e j : ℂ)) A =
        PowerSeries.C (R : ℂ) * (A ^ 2 * (1 - PowerSeries.C (M : ℂ) * A)⁻¹) ∧
      (∃ ρ : ℝ, 0 < ρ ∧ Summable (fun n : ℕ => ‖PowerSeries.coeff n A‖ * ρ ^ n)) ∧
      (∀ B : PowerSeries ℂ, PowerSeries.coeff 0 B = 0 → PowerSeries.coeff 1 B = 1 →
        complexFormalMajorantLHS (fun j => (e j : ℂ)) B =
          PowerSeries.C (R : ℂ) * (B ^ 2 * (1 - PowerSeries.C (M : ℂ) * B)⁻¹) → B = A) := by
  obtain ⟨h0, h1, hA⟩ := complexMajorantSolution_spec e R M he
  refine ⟨complexMajorantSolution e R M, h0, h1, hA, ?_, ?_⟩
  · exact theorem_II_1_1 e α R M he hlower hsub hα hR hM _ h0 h1 hA
  · intro B hB0 hB1 hB
    exact complexMajorantSolution_unique e R M he B hB0 hB1 hB

end SiegelMajorant

#print axioms SiegelMajorant.complexWeightedCoefficientSum_congr
#print axioms SiegelMajorant.complexVertexProduct_ofReal
#print axioms SiegelMajorant.complexWeightedCoefficientSum_ofReal
#print axioms SiegelMajorant.complexMajorantSolution_coeff
#print axioms SiegelMajorant.complexMajorantSolution_recurrence
#print axioms SiegelMajorant.complexMajorantSequence_unique
#print axioms SiegelMajorant.complexMajorantSolution_spec
#print axioms SiegelMajorant.complexMajorantSolution_unique
#print axioms SiegelMajorant.complexMajorantSolution_exists_unique
#print axioms SiegelMajorant.theorem_II_1_1
#print axioms SiegelMajorant.theorem_II_1_1_exists
