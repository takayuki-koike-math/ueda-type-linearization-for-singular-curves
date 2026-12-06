module
public import UedaTypeLinearization.Preparation.DistinguishedDivision
public import UedaTypeLinearization.Preparation.DistinguishedDivisibility
public import UedaTypeLinearization.Background.AnalyticGermNoetherian

/-! A distinguished polynomial irreducible as an analytic germ is prime as
an analytic germ. Algebraic UFD is used only for the proved coefficient DVR. -/
@[expose] public section
open Set Filter Polynomial
open scoped Topology
namespace Ueda.Extension.AnalyticPlaneGerm
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem monic_divisor_eq_one_of_unit_image (p q : AnalyticCoefficientGerm[X])
    (n : ℕ) (hc : p.map AnalyticCoefficientGerm.value = X ^ n)
    (hq : q.Monic) (hd : q ∣ p) (hu : IsUnit (polynomial q)) : q = 1 := by
  have hn : (q.map AnalyticCoefficientGerm.value).eval 0 ≠ 0 := by
    have hv := (isUnit_iff_value_ne_zero (polynomial q)).mp hu
    change Germ.value (AnalyticCoefficientGerm.planePolynomial q) ≠ 0 at hv
    rwa [AnalyticCoefficientGerm.planePolynomial_value q] at hv
  by_contra hq1
  have hdeg : 0 < (q.map AnalyticCoefficientGerm.value).natDegree := by
    rw [hq.natDegree_map]
    exact Nat.pos_of_ne_zero (fun h => hq1 (hq.natDegree_eq_zero.mp h))
  obtain ⟨a, ha⟩ := Complex.exists_root (Polynomial.natDegree_pos_iff_degree_pos.mp hdeg)
  change (q.map AnalyticCoefficientGerm.value).eval a = 0 at ha
  obtain ⟨r, hr⟩ := Polynomial.map_dvd AnalyticCoefficientGerm.value hd
  have hz : a ^ n = 0 := by
    have he := congrArg (Polynomial.eval a) hr
    rw [hc] at he
    simpa only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, ha, zero_mul] using he
  exact hn (by simpa only [eq_zero_of_pow_eq_zero hz] using ha)

theorem distinguished_irreducible_of_image (p : AnalyticCoefficientGerm[X])
    (hp : p.Monic) (hc : p.map AnalyticCoefficientGerm.value = X ^ p.natDegree)
    (hi : Irreducible (polynomial p)) : Irreducible p := by
  have hp1 : p ≠ 1 := by
    intro h
    apply hi.not_isUnit
    simp only [h, map_one, isUnit_one]
  apply (Polynomial.irreducible_of_monic hp hp1).mpr
  intro f g hf hg hfg
  have hm : polynomial p = polynomial f * polynomial g := by rw [← hfg, map_mul]
  rcases hi.isUnit_or_isUnit hm with h | h
  · exact Or.inl (monic_divisor_eq_one_of_unit_image p f p.natDegree hc hf
      ⟨g, hfg.symm⟩ h)
  · exact Or.inr (monic_divisor_eq_one_of_unit_image p g p.natDegree hc hg
      ⟨f, hfg.symm.trans (mul_comm f g)⟩ h)

theorem distinguished_image_prime (hA : Background.PlaneHolomorphicAnalytic)
    (p : AnalyticCoefficientGerm[X]) (hp : p.Monic)
    (hc : p.map AnalyticCoefficientGerm.value = X ^ p.natDegree)
    (hi : Irreducible (polynomial p)) : Prime (polynomial p) := by
  have hprime : Prime p := (distinguished_irreducible_of_image p hp hc hi).prime
  refine ⟨hi.ne_zero, hi.not_isUnit, ?_⟩
  intro a b hab
  obtain ⟨r, _, u, ha⟩ := distinguished_division hA p hp hc a
  obtain ⟨s, _, v, hb⟩ := distinguished_division hA p hp hc b
  have he : a * b = polynomial (r * s) +
      polynomial p * (polynomial r * v + u * polynomial s + polynomial p * u * v) := by
    rw [ha, hb, map_mul]
    ring
  rw [he] at hab
  have hrs : polynomial p ∣ polynomial (r * s) :=
    (dvd_add_left (dvd_mul_right _ _)).mp hab
  have halg := (distinguished_dvd_iff hA p (r * s) hp hc).mp hrs
  rcases hprime.dvd_or_dvd halg with hr | hs
  · exact Or.inl (ha ▸ dvd_add (map_dvd polynomial hr) (dvd_mul_right _ _))
  · exact Or.inr (hb ▸ dvd_add (map_dvd polynomial hs) (dvd_mul_right _ _))

end
end Ueda.Extension.AnalyticPlaneGerm
