module

public import SiegelMajorant.FormalMajorantEquation
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# Construction and uniqueness of the normalized formal solution

Koike's lecture notes v1.2, Remark II.1.2 (pp. 207–208).
The ordered-composition recurrence determines all coefficients of the
real formal solution. We construct it by well-founded recursion, prove
uniqueness, and apply the already verified convergence theorem.
-/

open scoped BigOperators

namespace SiegelMajorant

private theorem solution_vertex_congr (f g : ℕ → ℝ) (xs : List ℕ)
    (h : ∀ j ∈ xs, f j = g j) : vertexProduct f xs = vertexProduct g xs := by
  induction xs with
  | nil => simp [vertexProduct]
  | cons a xs ih =>
    simp only [vertexProduct]
    rw [h a (by simp), ih (fun j hj => h j (List.mem_cons_of_mem a hj))]

/-- The weighted sum in (60) depends only on earlier coefficients. -/
public theorem weightedCoefficientSum_congr (R M : ℝ) (f g : ℕ → ℝ) (k : ℕ)
    (h : ∀ j < k, f j = g j) :
    weightedCoefficientSum R M f k = weightedCoefficientSum R M g k := by
  simp only [weightedCoefficientSum]
  apply Finset.sum_congr rfl
  intro xs hx
  rw [solution_vertex_congr f g xs
    (fun j hj => h j (coefficient_part_lt k xs hx j hj).2)]

private noncomputable def solutionStep (e : ℕ → ℝ) (R M : ℝ) (k : ℕ)
    (prev : ∀ j : ℕ, j < k → ℝ) : ℝ :=
  if k = 0 then 0 else
    if 2 ≤ k then
      weightedCoefficientSum R M (fun j : ℕ => if h : j < k then prev j h else 0) k /
        e (k - 1)
    else 1

/-- The coefficients of the solution of (59). -/
public noncomputable def majorantSolutionSequence (e : ℕ → ℝ) (R M : ℝ) : ℕ → ℝ :=
  Nat.lt_wfRel.wf.fix (C := fun _ => ℝ) (solutionStep e R M)

private theorem majorantSolutionSequence_step (e : ℕ → ℝ) (R M : ℝ) (k : ℕ) :
    majorantSolutionSequence e R M k =
      solutionStep e R M k (fun j _ => majorantSolutionSequence e R M j) := by
  exact WellFounded.fix_eq Nat.lt_wfRel.wf (solutionStep e R M) k

public theorem majorantSolutionSequence_zero (e : ℕ → ℝ) (R M : ℝ) :
    majorantSolutionSequence e R M 0 = 0 := by
  rw [majorantSolutionSequence_step]
  simp [solutionStep]

public theorem majorantSolutionSequence_one (e : ℕ → ℝ) (R M : ℝ) :
    majorantSolutionSequence e R M 1 = 1 := by
  rw [majorantSolutionSequence_step]
  norm_num [solutionStep]

/-- Recursive definition in quotient form. -/
public theorem majorantSolutionSequence_div (e : ℕ → ℝ) (R M : ℝ)
    (k : ℕ) (hk : 2 ≤ k) :
    majorantSolutionSequence e R M k =
      weightedCoefficientSum R M (majorantSolutionSequence e R M) k / e (k - 1) := by
  rw [majorantSolutionSequence_step]
  have hk0 : k ≠ 0 := by omega
  unfold solutionStep
  rw [if_neg hk0, if_pos hk]
  have hc : weightedCoefficientSum R M
      (fun j : ℕ => if _h : j < k then majorantSolutionSequence e R M j else 0) k =
        weightedCoefficientSum R M (majorantSolutionSequence e R M) k := by
    apply weightedCoefficientSum_congr
    intro j hj
    simp [hj]
  rw [hc]

/-- The constructed sequence satisfies the exact recurrence (60). -/
public theorem majorantSolutionSequence_eq (e : ℕ → ℝ) (R M : ℝ)
    (he : ∀ j : ℕ, 0 < j → 0 < e j) (k : ℕ) (hk : 2 ≤ k) :
    e (k - 1) * majorantSolutionSequence e R M k =
      weightedCoefficientSum R M (majorantSolutionSequence e R M) k := by
  have hne : e (k - 1) ≠ 0 := (he _ (by omega)).ne'
  calc
    _ = majorantSolutionSequence e R M k * e (k - 1) := mul_comm _ _
    _ = _ := (eq_div_iff hne).mp (majorantSolutionSequence_div e R M k hk)

/-- Initial values and the exact recurrence determine the coefficients uniquely. -/
public theorem majorantSolutionSequence_unique (e a : ℕ → ℝ) (R M : ℝ)
    (he : ∀ j : ℕ, 0 < j → 0 < e j) (ha0 : a 0 = 0) (ha1 : a 1 = 1)
    (ha : ∀ k : ℕ, 2 ≤ k → e (k - 1) * a k = weightedCoefficientSum R M a k)
    (k : ℕ) : a k = majorantSolutionSequence e R M k := by
  refine Nat.lt_wfRel.wf.induction
    (C := fun n : ℕ => a n = majorantSolutionSequence e R M n) k (fun n ih => ?_)
  by_cases hn0 : n = 0
  · subst n
    rw [ha0, majorantSolutionSequence_zero]
  · by_cases hn1 : n = 1
    · subst n
      rw [ha1, majorantSolutionSequence_one]
    · have hn2 : 2 ≤ n := by omega
      have hne : e (n - 1) ≠ 0 := (he _ (by omega)).ne'
      calc
        a n = weightedCoefficientSum R M a n / e (n - 1) := by
          apply (eq_div_iff hne).mpr
          rw [mul_comm (a n) (e (n - 1))]
          exact ha n hn2
        _ = weightedCoefficientSum R M (majorantSolutionSequence e R M) n /
            e (n - 1) := by
          rw [weightedCoefficientSum_congr R M a (majorantSolutionSequence e R M) n
            (fun j hj => ih j hj)]
        _ = majorantSolutionSequence e R M n :=
          (majorantSolutionSequence_div e R M n hn2).symm

/-- The actual real formal power series defined by the recurrence. -/
public noncomputable def formalMajorantSolution (e : ℕ → ℝ) (R M : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (majorantSolutionSequence e R M)

public theorem formalMajorantSolution_coeff (e : ℕ → ℝ) (R M : ℝ) (n : ℕ) :
    PowerSeries.coeff n (formalMajorantSolution e R M) = majorantSolutionSequence e R M n := by
  simp only [formalMajorantSolution, PowerSeries.coeff_mk]

/-- The constructed series is normalized and satisfies the formal equation (59). -/
public theorem formalMajorantSolution_spec (e : ℕ → ℝ) (R M : ℝ)
    (he : ∀ j : ℕ, 0 < j → 0 < e j) :
    PowerSeries.coeff 0 (formalMajorantSolution e R M) = 0 ∧
    PowerSeries.coeff 1 (formalMajorantSolution e R M) = 1 ∧
    formalMajorantLHS e (formalMajorantSolution e R M) =
      PowerSeries.C R * ((formalMajorantSolution e R M) ^ 2 *
        (1 - PowerSeries.C M * formalMajorantSolution e R M)⁻¹) := by
  have h0 : PowerSeries.coeff 0 (formalMajorantSolution e R M) = 0 := by
    rw [formalMajorantSolution_coeff, majorantSolutionSequence_zero]
  have h1 : PowerSeries.coeff 1 (formalMajorantSolution e R M) = 1 := by
    rw [formalMajorantSolution_coeff, majorantSolutionSequence_one]
  refine ⟨h0, h1, ?_⟩
  apply (formal_equation_iff_recurrence e R M _ h0).mpr
  intro n hn
  simp only [formalMajorantSolution_coeff]
  exact majorantSolutionSequence_eq e R M he n hn

/-- Every normalized real formal solution of (59) is the constructed series. -/
public theorem formalMajorantSolution_unique (e : ℕ → ℝ) (R M : ℝ)
    (he : ∀ j : ℕ, 0 < j → 0 < e j) (A : PowerSeries ℝ)
    (h0 : PowerSeries.coeff 0 A = 0) (h1 : PowerSeries.coeff 1 A = 1)
    (hA : formalMajorantLHS e A =
      PowerSeries.C R * (A ^ 2 * (1 - PowerSeries.C M * A)⁻¹)) :
    A = formalMajorantSolution e R M := by
  have ha := (formal_equation_iff_recurrence e R M A h0).mp hA
  apply PowerSeries.ext
  intro n
  rw [formalMajorantSolution_coeff]
  exact majorantSolutionSequence_unique e (fun j => PowerSeries.coeff j A) R M he h0 h1 ha n

/-- Existence and uniqueness of the normalized real formal solution. -/
public theorem formalMajorantSolution_exists_unique (e : ℕ → ℝ) (R M : ℝ)
    (he : ∀ j : ℕ, 0 < j → 0 < e j) :
    ∃! A : PowerSeries ℝ,
      PowerSeries.coeff 0 A = 0 ∧ PowerSeries.coeff 1 A = 1 ∧
      formalMajorantLHS e A =
        PowerSeries.C R * (A ^ 2 * (1 - PowerSeries.C M * A)⁻¹) := by
  refine ⟨formalMajorantSolution e R M, formalMajorantSolution_spec e R M he, ?_⟩
  intro A hA
  exact formalMajorantSolution_unique e R M he A hA.1 hA.2.1 hA.2.2

/-- Absolute convergence of the actual constructed normalized real series. -/
public theorem formalMajorantSolution_summable (e : ℕ → ℝ) (α R M : ℝ)
    (he : ∀ j : ℕ, 0 < j → 0 < e j)
    (hlower : ∀ j : ℕ, 0 < j → (2 * (j : ℝ)) ^ (-α) ≤ e j)
    (hsub : ∀ p q : ℕ, q < p → 0 < q → e (p - q) ≤ e p + e q)
    (hα : 0 < α) (hR : 0 < R) (hM : 0 < M) :
    ∃ ρ : ℝ, 0 < ρ ∧
      Summable (fun n : ℕ => |PowerSeries.coeff n (formalMajorantSolution e R M)| * ρ ^ n) := by
  obtain ⟨h0, h1, hA⟩ := formalMajorantSolution_spec e R M he
  exact formal_solution_summable e α R M he hlower hsub hα hR hM _ h0 h1 hA

end SiegelMajorant

#print axioms SiegelMajorant.weightedCoefficientSum_congr
#print axioms SiegelMajorant.majorantSolutionSequence_zero
#print axioms SiegelMajorant.majorantSolutionSequence_one
#print axioms SiegelMajorant.majorantSolutionSequence_div
#print axioms SiegelMajorant.majorantSolutionSequence_eq
#print axioms SiegelMajorant.majorantSolutionSequence_unique
#print axioms SiegelMajorant.formalMajorantSolution_coeff
#print axioms SiegelMajorant.formalMajorantSolution_spec
#print axioms SiegelMajorant.formalMajorantSolution_unique
#print axioms SiegelMajorant.formalMajorantSolution_exists_unique
#print axioms SiegelMajorant.formalMajorantSolution_summable
