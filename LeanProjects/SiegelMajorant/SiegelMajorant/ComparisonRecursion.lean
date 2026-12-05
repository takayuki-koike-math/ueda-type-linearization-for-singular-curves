module

public import SiegelMajorant.CoefficientMajorant

/-!
# Construction of the comparison coefficients

Koike's lecture notes v1.2, pp. 210–212, equations (64), (66), (68).
Here we construct the unique real sequence satisfying the ordered-composition
recurrence (66) and the initial values b₀ = 0, b₁ = 1. Convergence and the
connection to the formal power series equation are separate tasks.
-/

open scoped BigOperators

namespace SiegelMajorant

private theorem comparison_vertex_congr (f g : ℕ → ℝ) (xs : List ℕ)
    (h : ∀ j ∈ xs, f j = g j) : vertexProduct f xs = vertexProduct g xs := by
  induction xs with
  | nil => simp [vertexProduct]
  | cons a xs ih =>
    simp only [vertexProduct]
    rw [h a (by simp), ih (fun j hj => h j (List.mem_cons_of_mem a hj))]

/-- The coefficient sum at k depends only on the coefficients below k. -/
public theorem coefficientSum_congr (f g : ℕ → ℝ) (k : ℕ)
    (h : ∀ j < k, f j = g j) : coefficientSum f k = coefficientSum g k := by
  simp only [coefficientSum]
  apply Finset.sum_congr rfl
  intro xs hx
  exact comparison_vertex_congr f g xs
    (fun j hj => h j (coefficient_part_lt k xs hx j hj).2)

private noncomputable def comparisonStep (k : ℕ)
    (prev : ∀ j : ℕ, j < k → ℝ) : ℝ :=
  if k = 0 then 0 else
    if 2 ≤ k then
      coefficientSum (fun j : ℕ => if h : j < k then prev j h else 0) k
    else 1

/-- The comparison coefficient sequence, defined by well-founded recursion. -/
public noncomputable def comparisonSequence : ℕ → ℝ :=
  Nat.lt_wfRel.wf.fix (C := fun _ => ℝ) comparisonStep

private theorem comparisonSequence_step (k : ℕ) :
    comparisonSequence k = comparisonStep k (fun j _ => comparisonSequence j) := by
  exact WellFounded.fix_eq Nat.lt_wfRel.wf comparisonStep k

/-- The constant coefficient is zero. -/
public theorem comparisonSequence_zero : comparisonSequence 0 = 0 := by
  rw [comparisonSequence_step]
  simp [comparisonStep]

/-- The normalized linear coefficient is one. -/
public theorem comparisonSequence_one : comparisonSequence 1 = 1 := by
  rw [comparisonSequence_step]
  norm_num [comparisonStep]

/-- The actual constructed sequence satisfies equation (66). -/
public theorem comparisonSequence_eq (k : ℕ) (hk : 2 ≤ k) :
    comparisonSequence k = coefficientSum comparisonSequence k := by
  rw [comparisonSequence_step]
  have hk0 : k ≠ 0 := by omega
  unfold comparisonStep
  rw [if_neg hk0, if_pos hk]
  apply coefficientSum_congr
  intro j hj
  simp [hj]

/-- The constructed coefficients are nonnegative, including at zero. -/
public theorem comparisonSequence_nonneg (k : ℕ) : 0 ≤ comparisonSequence k := by
  by_cases hk : k = 0
  · subst k
    rw [comparisonSequence_zero]
  · exact comparison_coeff_nonneg comparisonSequence comparisonSequence_one
      comparisonSequence_eq k (by omega)

/-- The recurrence and the two initial values uniquely determine the sequence. -/
public theorem comparisonSequence_unique (b : ℕ → ℝ)
    (hb0 : b 0 = 0) (hb1 : b 1 = 1)
    (hb : ∀ k : ℕ, 2 ≤ k → b k = coefficientSum b k) (k : ℕ) :
    b k = comparisonSequence k := by
  refine Nat.lt_wfRel.wf.induction
    (C := fun n : ℕ => b n = comparisonSequence n) k (fun n ih => ?_)
  by_cases hn0 : n = 0
  · subst n
    rw [hb0, comparisonSequence_zero]
  · by_cases hn1 : n = 1
    · subst n
      rw [hb1, comparisonSequence_one]
    · have hn2 : 2 ≤ n := by omega
      calc
        b n = coefficientSum b n := hb n hn2
        _ = coefficientSum comparisonSequence n :=
          coefficientSum_congr b comparisonSequence n (fun j hj => ih j hj)
        _ = comparisonSequence n := (comparisonSequence_eq n hn2).symm

/-- Equation (68) with the constructed comparison sequence, conditional only
on the normalized magnitude recurrence (67) and its initial/nonnegative values. -/
public theorem coefficient_majorant_constructed (e c : ℕ → ℝ)
    (he : ∀ j : ℕ, 0 < j → 0 < e j)
    (hc : ∀ j : ℕ, 0 < j → 0 ≤ c j) (hc1 : c 1 = 1)
    (ha : ∀ k : ℕ, 2 ≤ k → e (k - 1) * c k ≤ coefficientSum c k)
    (k : ℕ) (hk : 0 < k) :
    c k ≤ comparisonSequence k * deltaSequence e k := by
  exact coefficient_majorant_bound e c comparisonSequence he hc hc1
    comparisonSequence_one comparisonSequence_eq ha k hk

end SiegelMajorant

#print axioms SiegelMajorant.coefficientSum_congr
#print axioms SiegelMajorant.comparisonSequence_zero
#print axioms SiegelMajorant.comparisonSequence_one
#print axioms SiegelMajorant.comparisonSequence_eq
#print axioms SiegelMajorant.comparisonSequence_nonneg
#print axioms SiegelMajorant.comparisonSequence_unique
#print axioms SiegelMajorant.coefficient_majorant_constructed
