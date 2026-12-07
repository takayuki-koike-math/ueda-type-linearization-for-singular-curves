module
public import UedaTypeLinearization.Oka.PolynomialCoefficientMatrix

/-! ANNS (137) with the analytic coefficient ring restored: one finite
family of bounded-degree polynomial relations generates all such relations
over the actual coefficient germ ring at every nearby base point. -/
@[expose] public section
open Set Filter Polynomial
open scoped Topology BigOperators Classical
namespace Ueda.Oka
noncomputable section
open Extension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem coefficientMatrix_germ {ι : Type} (N : ℕ)
    (c : ι → Fin (N + 1) → ℂ → ℂ) (a : ℂ)
    (hc : ∀ i k, AnalyticAt ℂ (c i k) a) (l : Fin (2 * N + 1)) (ik : ι × Fin (N + 1))
    (hM : AnalyticAt ℂ
      (fun x => coefficientMatrix N (fun i => ofFn (N + 1) (fun k => c i k x)) l ik) a) :
    coefficientGermAt
      (fun x => coefficientMatrix N (fun i => ofFn (N + 1) (fun k => c i k x)) l ik) a hM =
      coefficientMatrix N (fun i => ofFn (N + 1)
        (fun k => coefficientGermAt (c i k) a (hc i k))) l ik := by
  classical
  simp only [coefficientMatrix, coeff_mul_X_pow']
  split_ifs with hkl
  · by_cases hlt : l.val - ik.2.val < N + 1
    · simp only [ofFn_coeff_eq_val_of_lt _ hlt]
    · simp only [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hlt)]
      rfl
  · rfl

structure UniformPolynomialRelationGenerators {ι : Type} [Fintype ι] (N : ℕ)
    (c : ι → Fin (N + 1) → ℂ → ℂ) where
  domain : Set ℂ
  isOpen : IsOpen domain
  point_mem : (0 : ℂ) ∈ domain
  analytic : ∀ i k, AnalyticOnNhd ℂ (c i k) domain
  count : ℕ
  coefficient : Fin count → ι × Fin (N + 1) → ℂ → ℂ
  coefficient_analytic : ∀ l ik, AnalyticOnNhd ℂ (coefficient l ik) domain
  relation : ∀ l x, x ∈ domain →
    (∑ i, ofFn (N + 1) (fun k => c i k x) *
      ofFn (N + 1) (fun k => coefficient l (i, k) x)) = 0
  generates : ∀ a (ha : a ∈ domain) (r : ι → AnalyticCoefficientGerm[X]),
    (∀ i, (r i).natDegree ≤ N) →
    (∑ i, ofFn (N + 1) (fun k => coefficientGermAt (c i k) a (analytic i k a ha)) * r i) = 0 →
    ∃ d : Fin count → AnalyticCoefficientGerm, ∀ i,
      r i = ∑ l, C (d l) * ofFn (N + 1)
        (fun k => coefficientGermAt (coefficient l (i, k)) a (coefficient_analytic l (i, k) a ha))

theorem exists_uniformPolynomialRelationGenerators {ι : Type} [Fintype ι] (N : ℕ)
    (c : ι → Fin (N + 1) → ℂ → ℂ) (hc : ∀ i k, AnalyticAt ℂ (c i k) 0) :
    Nonempty (UniformPolynomialRelationGenerators N c) := by
  classical
  let M (l : Fin (2 * N + 1)) (ik : ι × Fin (N + 1)) (x : ℂ) :=
    coefficientMatrix N (fun i => ofFn (N + 1) (fun k => c i k x)) l ik
  obtain ⟨D⟩ := exists_finiteMatrixGenerators_zero_center M (coefficientMatrix_analytic N c 0 hc)
  have hce : ∀ᶠ x in 𝓝 (0 : ℂ), ∀ i k, AnalyticAt ℂ (c i k) x :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr
      (fun k => (hc i k).eventually_analyticAt))
  obtain ⟨T, hTsub, hT, h0T⟩ := mem_nhds_iff.mp hce
  let U := T ∩ D.domain
  have hU : IsOpen U := hT.inter D.isOpen
  have h0U : (0 : ℂ) ∈ U := ⟨h0T, D.point_mem⟩
  have hcU (i : ι) (k : Fin (N + 1)) : AnalyticOnNhd ℂ (c i k) U :=
    fun x hx => hTsub hx.1 i k
  have hGU (l : Fin D.count) (ik : ι × Fin (N + 1)) :
      AnalyticOnNhd ℂ (D.generator ik l) U := fun x hx => D.generator_analytic ik l x hx.2
  refine ⟨{ domain := U, isOpen := hU, point_mem := h0U, analytic := hcU,
            count := D.count, coefficient := fun l ik => D.generator ik l,
            coefficient_analytic := hGU, relation := ?_, generates := ?_ }⟩
  · intro l x hx
    apply (bounded_relation_iff_coefficient_kernel N
      (fun i => ofFn (N + 1) (fun k => c i k x))
      (fun i => Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _))
      (fun ik => D.generator ik l x)).mpr
    intro s
    exact D.relation s l x hx.2
  · intro a ha r hr hrel
    let P (i : ι) := ofFn (N + 1) (fun k => coefficientGermAt (c i k) a (hcU i k a ha))
    let v (ik : ι × Fin (N + 1)) := (r ik.1).coeff ik.2.val
    have hrec (i : ι) : ofFn (N + 1) (fun k => v (i, k)) = r i :=
      ofFn_comp_toFn_eq_id_of_natDegree_lt (n := N + 1) (p := r i) (by have h := hr i; omega)
    have hv : ∀ s, (∑ ik, coefficientMatrix N P s ik * v ik) = 0 := by
      apply (bounded_relation_iff_coefficient_kernel N P
        (fun i => Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _)) v).mp
      simpa only [hrec] using hrel
    have hvM (s : Fin (2 * N + 1)) :
        (∑ ik, coefficientGermAt (M s ik) a (D.analytic s ik a ha.2) * v ik) = 0 := by
      simpa only [M, coefficientMatrix_germ N c a (fun i k => hcU i k a ha)] using hv s
    obtain ⟨d, hd⟩ := D.generates a ha.2 v hvM
    refine ⟨d, ?_⟩
    intro i
    apply Polynomial.ext
    intro k
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply, coeff_C_mul]
    by_cases hk : k < N + 1
    · simp only [ofFn_coeff_eq_val_of_lt _ hk]
      simpa only [mul_comm] using hd (i, ⟨k, hk⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (by have h := hr i; omega)]
      simp only [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hk), mul_zero, Finset.sum_const_zero]

end
end Ueda.Oka
