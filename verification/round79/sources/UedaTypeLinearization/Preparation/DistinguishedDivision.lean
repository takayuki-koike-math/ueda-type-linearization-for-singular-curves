module
public import UedaTypeLinearization.Preparation.PolynomialRepresentatives
public import UedaTypeLinearization.Background.PreparedGermDivision

/-! Every actual plane germ has a polynomial remainder modulo any monic
distinguished polynomial over the convergent coefficient-germ ring. -/
@[expose] public section
open Set Filter Metric Polynomial
open scoped Topology
namespace Ueda.Extension.AnalyticPlaneGerm
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem distinguished_division (hA : Background.PlaneHolomorphicAnalytic)
    (p : AnalyticCoefficientGerm[X]) (hp : p.Monic)
    (hc : p.map AnalyticCoefficientGerm.value = X ^ p.natDegree)
    (g : AnalyticPlaneGerm) :
    ∃ r : AnalyticCoefficientGerm[X], r.degree < (p.natDegree : WithBot ℕ) ∧
      ∃ q : AnalyticPlaneGerm, g = polynomial r + polynomial p * q := by
  let n := p.natDegree
  let c := coefficientFunction p
  have htopg : ∀ᶠ x in 𝓝 (0 : ℂ), c x n = 1 := by
    apply Germ.coe_eq.mp
    change ((p.coeff n).representative : Germ (𝓝 (0 : ℂ)) ℂ) = 1
    rw [(p.coeff n).representative_germ]
    have hh : p.coeff n = 1 := hp.coeff_natDegree
    rw [hh]
    rfl
  have han : ∀ᶠ x in 𝓝 (0 : ℂ), ∀ i : Fin (n + 1), AnalyticAt ℂ (fun x => c x i) x :=
    Filter.eventually_all.mpr (fun i => (p.coeff i).representative_analytic.eventually_analyticAt)
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.mp (han.and htopg)
  have hlow (i : ℕ) (hi : i < n) : c 0 i = 0 := by
    have hv : c 0 i = AnalyticCoefficientGerm.value (p.coeff i) :=
      congrArg Germ.value (p.coeff i).representative_germ
    rw [hv, ← coeff_map, hc, coeff_X_pow]
    simp [show i ≠ p.natDegree from ne_of_lt hi]
  obtain ⟨r, hr, q, hq, he⟩ := prepared_polynomial_divides_every_germ hA c n R hR
    (fun i hi x hx => (hball x hx).1 ⟨i, hi⟩) (fun x hx => (hball x hx).2)
    hlow g.representative g.representative_analytic
  refine ⟨r, hr, ofFun q hq, ?_⟩
  apply Subtype.ext
  change g.val = AnalyticCoefficientGerm.planePolynomial r +
    (polynomial p).val * (q : Germ (𝓝 (0 : ℂ × ℂ)) ℂ)
  have hpg := congrArg Subtype.val (polynomialFunction_germ p (n + 1)
    (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))))
  rw [← g.representative_germ, ← hpg]
  exact he

end
end Ueda.Extension.AnalyticPlaneGerm
