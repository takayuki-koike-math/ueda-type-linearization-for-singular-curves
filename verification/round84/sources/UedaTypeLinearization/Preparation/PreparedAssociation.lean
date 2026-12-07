module
public import UedaTypeLinearization.Preparation.GermPreparation
public import UedaTypeLinearization.Preparation.PolynomialRepresentatives

/-! Every nonzero nonunit analytic plane germ becomes associated to an
actual distinguished coefficient polynomial after invertible linear coordinates. -/
@[expose] public section
open Set Filter Metric Polynomial
open scoped Topology
namespace Ueda.Extension.AnalyticPlaneGerm
noncomputable section
set_option backward.isDefEq.respectTransparency false

def linearEquiv (L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ)) : AnalyticPlaneGerm ≃+* AnalyticPlaneGerm where
  toFun := pullLinear L
  invFun := pullLinear L.symm
  left_inv := pullLinear_symm_apply L
  right_inv := by
    intro f
    change pullLinear L (pullLinear L.symm f) = f
    simpa only [ContinuousLinearEquiv.symm_symm] using pullLinear_symm_apply L.symm f
  map_add' := (pullLinear L).map_add
  map_mul' := (pullLinear L).map_mul

theorem exists_prepared_associate (hA : Background.PlaneHolomorphicAnalytic)
    (f : AnalyticPlaneGerm) (hf : f ≠ 0) (hv : value f = 0) :
    ∃ (L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ)) (p : AnalyticCoefficientGerm[X]),
      p.Monic ∧ p.map AnalyticCoefficientGerm.value = X ^ p.natDegree ∧
        Associated (linearEquiv L f) (polynomial p) := by
  obtain ⟨δ, hδ, hs⟩ := Metric.eventually_nhds_iff_ball.mp f.representative_analytic.eventually_analyticAt
  have hs0 : f.representative 0 = 0 := (congrArg Germ.value f.representative_germ).trans hv
  have hn : ¬ ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), f.representative z = 0 := by
    intro hz
    apply hf
    apply Subtype.ext
    rw [← f.representative_germ]
    exact Germ.coe_eq.mpr hz
  obtain ⟨L, hL⟩ := Preparation.exists_regular_direction isOpen_ball (mem_ball_self hδ)
    f.representative hs hs0 hn
  obtain ⟨P⟩ := Preparation.exists_germPreparation hA (f.representative ∘ L)
    (f.representative_analytic.comp_of_eq (L.analyticAt 0) (map_zero L)) hL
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
  have he : linearEquiv L f = u * polynomial p := by
    apply Subtype.ext
    change f.val.compTendsto L (linear_tendsto_zero L) =
      (P.unit : Germ (𝓝 (0 : ℂ × ℂ)) ℂ) * AnalyticCoefficientGerm.planePolynomial p
    rw [← f.representative_germ,
      AnalyticCoefficientGerm.finite_polynomial_plane a P.coefficient (P.degree + 1) (fun _ _ => rfl)]
    exact Germ.coe_eq.mpr P.factorization
  refine ⟨L, p, hp, ?_, ?_⟩
  · simpa only [hdegree] using hcentral
  · rw [he]
    exact associated_unit_mul_left _ _ hu

end
end Ueda.Extension.AnalyticPlaneGerm
