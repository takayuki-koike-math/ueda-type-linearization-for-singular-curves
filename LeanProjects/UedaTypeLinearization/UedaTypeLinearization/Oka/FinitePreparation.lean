module
public import UedaTypeLinearization.Oka.SimultaneousRegularDirection

/-! Finite polynomial-unit preparations, including zero germs, and padding
their coefficient vectors to a common degree. -/
@[expose] public section
open Set Filter Polynomial
open scoped Topology BigOperators Classical
namespace Ueda.Oka
noncomputable section
open Extension
set_option backward.isDefEq.respectTransparency false

structure AnalyticUnitPolynomialFactor (f : ℂ × ℂ → ℂ) where
  degree : ℕ
  coefficient : Fin (degree + 1) → ℂ → ℂ
  coefficient_analytic : ∀ k, AnalyticAt ℂ (coefficient k) 0
  unit : ℂ × ℂ → ℂ
  unit_analytic : AnalyticAt ℂ unit 0
  unit_nonzero : unit 0 ≠ 0
  factorization : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), f z = unit z * polynomialFamily coefficient z
  monic_or_zero : (∀ x, coefficient (Fin.last degree) x = 1) ∨
    (degree = 0 ∧ ∀ k x, coefficient k x = 0)

theorem factor_of_germPreparation {f : ℂ × ℂ → ℂ} (P : Preparation.GermPreparation f) :
    Nonempty (AnalyticUnitPolynomialFactor f) := by
  have he (z : ℂ × ℂ) : polynomialFamily (fun k : Fin (P.degree + 1) => fun x => P.coefficient x k) z =
      (coefficientPolynomial P.coefficient (P.degree + 1) z.1).eval z.2 := by
    rw [polynomialFamily_eq_sum, coefficientPolynomial_eval_sum, Finset.sum_range]
  exact ⟨{
    degree := P.degree
    coefficient := fun k x => P.coefficient x k
    coefficient_analytic := fun k => P.coefficient_analytic k
    unit := P.unit
    unit_analytic := P.unit_analytic
    unit_nonzero := P.unit_nonzero
    factorization := by simpa only [he] using P.factorization
    monic_or_zero := Or.inl P.leading_one }⟩

theorem factor_of_zero_germ (f : ℂ × ℂ → ℂ) (hf : AnalyticAt ℂ f 0)
    (hz : AnalyticPlaneGerm.ofFun f hf = 0) : Nonempty (AnalyticUnitPolynomialFactor f) := by
  have he : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), f z = 0 := Germ.coe_eq.mp (congrArg Subtype.val hz)
  refine ⟨{
    degree := 0
    coefficient := fun _ _ => 0
    coefficient_analytic := fun _ => analyticAt_const
    unit := fun _ => 1
    unit_analytic := analyticAt_const
    unit_nonzero := one_ne_zero
    factorization := ?_
    monic_or_zero := Or.inr ⟨rfl, fun _ _ => rfl⟩ }⟩
  simpa only [polynomialFamily_eq_sum, zero_mul, Finset.sum_const_zero, mul_zero] using he

theorem finite_preparation {ι : Type} [Fintype ι] (f : ι → ℂ × ℂ → ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) 0) :
    ∃ L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ), ∀ i,
      Nonempty (AnalyticUnitPolynomialFactor (fun z => f i (L z))) := by
  obtain ⟨L, hL⟩ := simultaneous_regular_direction f hf
  refine ⟨L, ?_⟩
  intro i
  have hfi : AnalyticAt ℂ (fun z => f i (L z)) 0 :=
    (hf i).comp_of_eq (L.analyticAt 0) (map_zero L)
  by_cases hi : AnalyticPlaneGerm.ofFun (f i) (hf i) = 0
  · apply factor_of_zero_germ _ hfi
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    have he : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), f i z = 0 := Germ.coe_eq.mp (congrArg Subtype.val hi)
    exact (AnalyticPlaneGerm.linear_tendsto_zero L).eventually he
  · obtain ⟨P⟩ := Preparation.exists_germPreparation Background.planeHolomorphicAnalytic_proved
      (fun z => f i (L z)) hfi (hL i hi)
    exact factor_of_germPreparation P

def paddedCoefficient {d : ℕ} (c : Fin (d + 1) → ℂ → ℂ) (N : ℕ)
    (k : Fin (N + 1)) (x : ℂ) : ℂ := if hk : k.val < d + 1 then c ⟨k, hk⟩ x else 0

theorem paddedCoefficient_analytic {d : ℕ} (c : Fin (d + 1) → ℂ → ℂ)
    (hc : ∀ k, AnalyticAt ℂ (c k) 0) (N : ℕ) (k : Fin (N + 1)) :
    AnalyticAt ℂ (paddedCoefficient c N k) 0 := by
  by_cases hk : k.val < d + 1
  · have he : paddedCoefficient c N k = c ⟨k.val, hk⟩ := by
      funext x; simp only [paddedCoefficient, dif_pos hk]
    rw [he]
    exact hc _
  · have he : paddedCoefficient c N k = (fun _ => 0) := by
      funext x; simp only [paddedCoefficient, dif_neg hk]
    rw [he]
    exact analyticAt_const

theorem polynomialFamily_pad {d : ℕ} (c : Fin (d + 1) → ℂ → ℂ) (N : ℕ) (hdN : d ≤ N)
    (z : ℂ × ℂ) : polynomialFamily (paddedCoefficient c N) z = polynomialFamily c z := by
  apply congrArg (Polynomial.eval z.2)
  apply Polynomial.ext
  intro k
  by_cases hk : k < d + 1
  · have hkN : k < N + 1 := by omega
    rw [ofFn_coeff_eq_val_of_lt _ hkN, ofFn_coeff_eq_val_of_lt _ hk]
    simp only [paddedCoefficient, dif_pos hk]
  · rw [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hk)]
    by_cases hkN : k < N + 1
    · rw [ofFn_coeff_eq_val_of_lt _ hkN]
      simp only [paddedCoefficient, dif_neg hk]
    · exact ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hkN)

end
end Ueda.Oka
