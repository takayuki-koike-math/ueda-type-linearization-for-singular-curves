module
public import UedaTypeLinearization.Oka.FiniteMatrixRelations
public import UedaTypeLinearization.Oka.TranslatedPolynomialRelations
public import Mathlib.Algebra.Polynomial.OfFn

/-! The finite coefficient system in ANNS (137). Polynomial relations of
bounded degree are exactly the kernel of a finite coefficient matrix. -/
@[expose] public section
open Set Filter Polynomial
open scoped Topology BigOperators
namespace Ueda.Oka
noncomputable section
open Extension
set_option backward.isDefEq.respectTransparency false

def coefficientMatrix {R ι : Type*} [CommRing R] (N : ℕ) (P : ι → R[X])
    (l : Fin (2 * N + 1)) (ik : ι × Fin (N + 1)) : R :=
  (P ik.1 * X ^ ik.2.val).coeff l.val

theorem coefficient_relation_eq {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq R]
    (N : ℕ) (P : ι → R[X]) (a : ι × Fin (N + 1) → R) (l : Fin (2 * N + 1)) :
    (∑ i, P i * ofFn (N + 1) (fun k => a (i, k))).coeff l.val =
      ∑ ik, coefficientMatrix N P l ik * a ik := by
  simp only [ofFn_eq_sum_monomial, Finset.mul_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.coe_finsetSum, Finset.sum_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  have he : P i * monomial k.val (a (i, k)) = (P i * X ^ k.val) * C (a (i, k)) := by
    rw [← C_mul_X_pow_eq_monomial]
    ring
  rw [he, coeff_mul_C]
  rfl

theorem bounded_relation_iff_coefficient_kernel {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq R] (N : ℕ) (P : ι → R[X])
    (hP : ∀ i, (P i).natDegree ≤ N) (a : ι × Fin (N + 1) → R) :
    (∑ i, P i * ofFn (N + 1) (fun k => a (i, k))) = 0 ↔
      ∀ l : Fin (2 * N + 1), (∑ ik, coefficientMatrix N P l ik * a ik) = 0 := by
  constructor
  · intro he l
    rw [← coefficient_relation_eq, he, coeff_zero]
  · intro he
    apply Polynomial.ext
    intro l
    rw [coeff_zero]
    by_cases hl : l < 2 * N + 1
    · rw [coefficient_relation_eq N P a ⟨l, hl⟩]
      exact he ⟨l, hl⟩
    · apply coeff_eq_zero_of_natDegree_lt
      have hdeg : (∑ i, P i * ofFn (N + 1) (fun k => a (i, k))).natDegree ≤ N + N := by
        apply natDegree_sum_le_of_forall_le
        intro i _
        apply natDegree_mul_le_of_le (hP i)
        exact Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _)
      omega

theorem coefficientMatrix_analytic {ι : Type} (N : ℕ)
    (c : ι → Fin (N + 1) → ℂ → ℂ) (p : ℂ)
    (hc : ∀ i k, AnalyticAt ℂ (c i k) p) (l : Fin (2 * N + 1)) (ik : ι × Fin (N + 1)) :
    AnalyticAt ℂ (fun x => coefficientMatrix N (fun i => ofFn (N + 1) (fun k => c i k x)) l ik) p := by
  simp only [coefficientMatrix, coeff_mul_X_pow']
  split_ifs with hkl
  · by_cases hlt : l.val - ik.2.val < N + 1
    · simpa only [ofFn_coeff_eq_val_of_lt _ hlt] using hc ik.1 ⟨_, hlt⟩
    · simp only [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hlt)]
      exact analyticAt_const
  · exact analyticAt_const

end
end Ueda.Oka
