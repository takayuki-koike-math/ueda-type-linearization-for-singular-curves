module
public import UedaTypeLinearization.Analyticity.UnconditionalLocalAlgebra
public import UedaTypeLinearization.Preparation.DistinguishedDivision

/-! The polynomial part of ANNS III.1.42: a monic polynomial in the fibre
variable factors into its distinguished local factor and a polynomial which
is a unit in the actual plane germ ring. Preparation and uniqueness of
division are already proved; no coherence premise is needed. -/
@[expose] public section
open Set Filter Metric Polynomial
open scoped Topology
namespace Ueda.Extension.AnalyticPlaneGerm
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem prepared_polynomial_factor (f : ℂ × ℂ → ℂ) (hf : AnalyticAt ℂ f 0)
    (hn : ¬ ∀ᶠ y in 𝓝 (0 : ℂ), f (0, y) = 0) :
    ∃ (p : AnalyticCoefficientGerm[X]) (u : AnalyticPlaneGerm),
      p.Monic ∧ p.map AnalyticCoefficientGerm.value = X ^ p.natDegree ∧
      IsUnit u ∧ ofFun f hf = u * polynomial p := by
  obtain ⟨P⟩ := Preparation.exists_germPreparation Background.planeHolomorphicAnalytic_proved f hf hn
  let a (i : ℕ) : AnalyticCoefficientGerm :=
    AnalyticCoefficientGerm.ofFun (fun x => P.coefficient x i) (P.coefficient_analytic i)
  let p := finiteCoefficientPolynomial a (P.degree + 1)
  have hatop : a P.degree = 1 := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall P.leading_one
  obtain ⟨hp, hdegree⟩ := finiteCoefficientPolynomial_monic_degree a P.degree hatop
  change p.natDegree = P.degree at hdegree
  have hcentral : p.map AnalyticCoefficientGerm.value = X ^ P.degree := by
    rw [show p = finiteCoefficientPolynomial a (P.degree + 1) from rfl,
      finiteCoefficientPolynomial_map]
    apply Polynomial.ext
    intro i
    rw [finiteCoefficientPolynomial_coeff, coeff_X_pow]
    change (if i < P.degree + 1 then P.coefficient 0 i else 0) = if i = P.degree then 1 else 0
    by_cases hi : i = P.degree
    · subst i; simp [P.leading_one]
    · by_cases hlt : i < P.degree
      · simp [show i < P.degree + 1 by omega, hi, P.lower_zero i hlt]
      · simp [show ¬ i < P.degree + 1 by omega, hi]
  let u := ofFun P.unit P.unit_analytic
  have hu : IsUnit u := isUnit_of_value_ne_zero u P.unit_nonzero
  refine ⟨p, u, hp, by simpa only [hdegree] using hcentral, hu, ?_⟩
  apply Subtype.ext
  change (f : Germ (𝓝 (0 : ℂ × ℂ)) ℂ) =
    (P.unit : Germ (𝓝 (0 : ℂ × ℂ)) ℂ) * AnalyticCoefficientGerm.planePolynomial p
  rw [AnalyticCoefficientGerm.finite_polynomial_plane a P.coefficient (P.degree + 1) (fun _ _ => rfl)]
  exact Germ.coe_eq.mpr P.factorization

theorem monic_local_factor (p : AnalyticCoefficientGerm[X]) (hp : p.Monic) :
    ∃ Q H : AnalyticCoefficientGerm[X],
      Q.Monic ∧ Q.map AnalyticCoefficientGerm.value = X ^ Q.natDegree ∧
      H.Monic ∧ IsUnit (polynomial H) ∧ p = Q * H ∧
      Q.natDegree + H.natDegree = p.natDegree := by
  let N := p.natDegree + 1
  have hN : p.degree < (N : WithBot ℕ) := degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
  let f := polynomialFunction p N
  have hf : AnalyticAt ℂ f 0 := polynomialFunction_analytic p N
  have hn : ¬ ∀ᶠ y in 𝓝 (0 : ℂ), f (0, y) = 0 := by
    intro hz
    have he : ∀ᶠ y in 𝓝 (0 : ℂ), (p.map AnalyticCoefficientGerm.value).eval y = 0 := by
      simpa only [f, polynomialFunction_center p N hN] using hz
    have hzpoly : p.map AnalyticCoefficientGerm.value = 0 :=
      Polynomial.eq_zero_of_infinite_isRoot _ (infinite_of_mem_nhds (0 : ℂ) he)
    exact (hp.map AnalyticCoefficientGerm.value).ne_zero hzpoly
  obtain ⟨Q, u, hQ, hQc, hu, he⟩ := prepared_polynomial_factor f hf hn
  rw [show ofFun f hf = polynomial p from polynomialFunction_germ p N hN] at he
  have hd : polynomial Q ∣ polynomial p := by
    rw [he, mul_comm]; exact dvd_mul_right _ _
  obtain ⟨H, hPH⟩ :=
    (distinguished_dvd_iff Background.planeHolomorphicAnalytic_proved Q p hQ hQc).mp hd
  have hH : H.Monic := hQ.of_mul_monic_left (hPH ▸ hp)
  have hQu : polynomial Q ≠ 0 := fun h => hQ.ne_zero ((polynomial_eq_zero_iff Q).mp h)
  have hHu : polynomial H = u := by
    apply mul_left_cancel₀ hQu
    rw [← map_mul, ← hPH, he, mul_comm u]
  refine ⟨Q, H, hQ, hQc, hH, hHu.symm ▸ hu, hPH, ?_⟩
  rw [hPH, natDegree_mul hQ.ne_zero hH.ne_zero]

end
end Ueda.Extension.AnalyticPlaneGerm
