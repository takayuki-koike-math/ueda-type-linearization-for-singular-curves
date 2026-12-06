module
public import UedaTypeLinearization.Preparation.DivisionUniqueness
public import UedaTypeLinearization.Preparation.PolynomialRepresentatives

/-! Algebraic divisibility by a distinguished polynomial is reflected by
the actual analytic-plane-germ homomorphism. -/
@[expose] public section
open Set Filter Metric Polynomial
open scoped Topology BigOperators
namespace Ueda.Extension.AnalyticPlaneGerm
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem distinguished_remainder_zero (hA : Background.PlaneHolomorphicAnalytic)
    (p r : AnalyticCoefficientGerm[X]) (n : ℕ)
    (hp : p.degree < ((n + 1 : ℕ) : WithBot ℕ))
    (hc : p.map AnalyticCoefficientGerm.value = X ^ n)
    (hr : r.degree < (n : WithBot ℕ)) (hd : polynomial p ∣ polynomial r) : r = 0 := by
  obtain ⟨q, hq⟩ := hd
  let P := polynomialFunction p (n + 1)
  have hP : AnalyticAt ℂ P 0 := polynomialFunction_analytic p (n + 1)
  have hPc : ∀ᶠ y in 𝓝 (0 : ℂ), P (0, y) = y ^ n :=
    Eventually.of_forall (fun y => by
      dsimp [P]
      rw [polynomialFunction_center p (n + 1) hp, hc, eval_pow, eval_X])
  have he : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ),
      P z * q.representative z = polynomialFunction r n z := by
    apply Germ.coe_eq.mp
    change ((P : Germ (𝓝 (0 : ℂ × ℂ)) ℂ) *
      (q.representative : Germ (𝓝 (0 : ℂ × ℂ)) ℂ)) = _
    rw [q.representative_germ]
    have hpg := congrArg Subtype.val (polynomialFunction_germ p (n + 1) hp)
    have hrg := congrArg Subtype.val (polynomialFunction_germ r n hr)
    change (P : Germ (𝓝 (0 : ℂ × ℂ)) ℂ) = (polynomial p).val at hpg
    change (polynomialFunction r n : Germ (𝓝 (0 : ℂ × ℂ)) ℂ) = (polynomial r).val at hrg
    rw [hpg, hrg]
    exact (congrArg Subtype.val hq).symm
  have hzero := Preparation.germ_division_unique hA P q.representative hP
    q.representative_analytic n hPc (coefficientFunction r)
    (he.mono (fun z hz => hz.trans (coefficientPolynomial_eval_sum _ _ _ _)))
  have hqzero : q = 0 := by
    apply Subtype.ext
    rw [← q.representative_germ]
    exact Germ.coe_eq.mpr hzero
  apply (polynomial_eq_zero_iff r).mp
  rw [hq, hqzero, mul_zero]

theorem distinguished_dvd_iff (hA : Background.PlaneHolomorphicAnalytic)
    (p a : AnalyticCoefficientGerm[X]) (hp : p.Monic)
    (hc : p.map AnalyticCoefficientGerm.value = X ^ p.natDegree) :
    polynomial p ∣ polynomial a ↔ p ∣ a := by
  constructor
  · intro ha
    apply (modByMonic_eq_zero_iff_dvd hp).mp
    apply distinguished_remainder_zero hA p (a %ₘ p) p.natDegree
      (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))) hc
      (by simpa only [degree_eq_natDegree hp.ne_zero] using degree_modByMonic_lt a hp)
    rw [modByMonic_eq_sub_mul_div, map_sub, map_mul]
    exact dvd_sub ha (dvd_mul_right _ _)
  · exact map_dvd polynomial

end
end Ueda.Extension.AnalyticPlaneGerm
