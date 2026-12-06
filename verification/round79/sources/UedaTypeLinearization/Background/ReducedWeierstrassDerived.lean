module
public import UedaTypeLinearization.Background.CoefficientResultantGerms
public import UedaTypeLinearization.Background.PreparedRegularPuncture

/-! C03 itself, proved from the actual analytic germ ring and finite coefficient
resultant. No classical background argument or additional ring assumption. -/
@[expose] public section
open Set Filter Metric Polynomial
open scoped Topology
namespace Ueda
noncomputable section
open Extension Extension.AnalyticCoefficientGerm
set_option backward.isDefEq.respectTransparency false

theorem Background.reducedWeierstrassSimpleFibres_proved :
    Background.ReducedWeierstrassSimpleFibres := by
  intro c k hk R hR hc htop hlow hred
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  let a : ℕ → AnalyticCoefficientGerm := fun i =>
    if hi : i < k + 1 then ofFun (fun x => c x i) (hc i hi 0 h0) else 0
  have ha : ∀ i < k + 1, (a i).val = ((fun x => c x i) : Germ (𝓝 (0 : ℂ)) ℂ) := by
    intro i hi
    simp only [a, dif_pos hi, ofFun]
  have hatop : a k = 1 := by
    apply Subtype.ext
    rw [ha k (by omega)]
    apply Germ.coe_eq.mpr
    filter_upwards [isOpen_ball.mem_nhds h0] with x hx
    exact htop x hx
  let p := finiteCoefficientPolynomial a (k + 1)
  obtain ⟨hp, hdegree⟩ := finiteCoefficientPolynomial_monic_degree a k hatop
  have hcentral : p.map value = X ^ k := by
    rw [finite_polynomial_value_map a c (k + 1) ha]
    apply Polynomial.funext
    intro y
    simpa only [Polynomial.eval_pow, Polynomial.eval_X] using
      coefficientPolynomial_central_eval c k (htop 0 h0) hlow y
  have hplane := finite_polynomial_plane a c (k + 1) ha
  have hn : Polynomial.resultant p p.derivative ≠ 0 :=
    prepared_germ_resultant_ne_zero (K := FractionRing AnalyticCoefficientGerm)
      p hp k hcentral _ hplane hred
  have hfixed : Polynomial.resultant p p.derivative k (k - 1) ≠ 0 := by
    have hpd : p.natDegree = k := hdegree
    rw [Polynomial.natDegree_derivative, hpd] at hn
    exact hn
  have hnotzero : ¬ ∀ᶠ x in 𝓝 (0 : ℂ), coefficientResultant c k x = 0 := by
    intro hz
    apply hfixed
    apply Subtype.ext
    rw [finite_resultant_germ a c k ha]
    exact Germ.coe_eq.mpr hz
  change ¬ ∀ᶠ x in 𝓝 (0 : ℂ), ¬ (coefficientPolynomial c (k + 1) x).Separable
  intro hnot
  apply hnotzero
  filter_upwards [hnot, isOpen_ball.mem_nhds h0] with x hx hxR
  by_contra hd
  exact hx ((coefficientResultant_ne_zero_iff_separable c k hk x (htop x hxR)).mp hd)

end
end Ueda
