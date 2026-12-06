module
public import UedaTypeLinearization.Background.AnalyticCoefficientGerms
public import Mathlib.RingTheory.Valuation.Integral

/-! Integral closedness of the actual convergent analytic coefficient germ ring.
The isolated-zero factorization proves divisibility is total, hence this is a
valuation ring and is integrally closed. No new background fact is assumed. -/
@[expose] public section
open Set Filter
open scoped Topology
namespace Ueda.Extension.AnalyticCoefficientGerm
noncomputable section

def parameter : AnalyticCoefficientGerm := ofFun id analyticAt_id

theorem exists_parameter_pow_mul_unit (a : AnalyticCoefficientGerm) (ha : a ≠ 0) :
    ∃ n : ℕ, ∃ u : AnalyticCoefficientGermˣ, a = parameter ^ n * u := by
  have hn : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), a.representative z = 0 := by
    intro h
    apply ha
    apply Subtype.ext
    rw [← a.representative_germ]
    exact Germ.coe_eq.mpr h
  obtain ⟨n, g, hg, hg0, he⟩ :=
    a.representative_analytic.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  have hu : IsUnit (ofFun g hg) := (isUnit_iff_value_ne_zero _).mpr hg0
  obtain ⟨u, hu⟩ := hu
  refine ⟨n, u, ?_⟩
  rw [hu]
  apply Subtype.ext
  rw [← a.representative_germ]
  apply Germ.coe_eq.mpr
  change ∀ᶠ z in 𝓝 (0 : ℂ), a.representative z = z ^ n * g z
  simpa only [sub_zero, smul_eq_mul] using he

theorem analytic_germ_dvd_total (a b : AnalyticCoefficientGerm) : a ∣ b ∨ b ∣ a := by
  by_cases ha : a = 0
  · subst a; exact Or.inr (dvd_zero b)
  by_cases hb : b = 0
  · subst b; exact Or.inl (dvd_zero a)
  obtain ⟨m, u, he⟩ := exists_parameter_pow_mul_unit a ha
  obtain ⟨n, v, hf⟩ := exists_parameter_pow_mul_unit b hb
  have ha' : Associated (parameter ^ m) a := ⟨u, he.symm⟩
  have hb' : Associated (parameter ^ n) b := ⟨v, hf.symm⟩
  rcases le_total m n with h | h
  · exact Or.inl (ha'.symm.dvd.trans ((pow_dvd_pow parameter h).trans hb'.dvd))
  · exact Or.inr (hb'.symm.dvd.trans ((pow_dvd_pow parameter h).trans ha'.dvd))

instance analyticCoefficientValuationRing : ValuationRing AnalyticCoefficientGerm :=
  ValuationRing.iff_dvd_total.mpr ⟨analytic_germ_dvd_total⟩

instance analyticCoefficientIntegrallyClosed : IsIntegrallyClosed AnalyticCoefficientGerm :=
  (ValuationRing.integers AnalyticCoefficientGerm (FractionRing AnalyticCoefficientGerm)).isIntegrallyClosed

end
end Ueda.Extension.AnalyticCoefficientGerm
