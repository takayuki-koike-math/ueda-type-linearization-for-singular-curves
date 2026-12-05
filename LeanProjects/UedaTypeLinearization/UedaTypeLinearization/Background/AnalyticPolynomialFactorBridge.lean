module
public import UedaTypeLinearization.Background.AnalyticCoefficientGerms
public import UedaTypeLinearization.Background.WeierstrassFractionAlgebra
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Lift a polynomial factorization over actual analytic coefficient germs to
analytic functions on the plane, so the existing reduced-equation condition
can be applied without assuming generic simple fibres. -/
@[expose] public section
open Set Filter Polynomial
open scoped Topology
namespace Ueda.Extension
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace AnalyticCoefficientGerm

def toPlane : AnalyticCoefficientGerm →+* Germ (𝓝 (0 : ℂ × ℂ)) ℂ where
  toFun a := a.val.compTendsto Prod.fst continuous_fst.continuousAt
  map_one' := rfl
  map_zero' := rfl
  map_add' := by
    rintro ⟨a, f, hf, rfl⟩ ⟨b, g, hg, rfl⟩
    rfl
  map_mul' := by
    rintro ⟨a, f, hf, rfl⟩ ⟨b, g, hg, rfl⟩
    rfl

def planePolynomial : AnalyticCoefficientGerm[X] →+* Germ (𝓝 (0 : ℂ × ℂ)) ℂ :=
  Polynomial.eval₂RingHom toPlane ((fun z : ℂ × ℂ => z.2) : Germ (𝓝 (0 : ℂ × ℂ)) ℂ)

theorem planePolynomial_representative (p : AnalyticCoefficientGerm[X]) :
    ∃ f : ℂ × ℂ → ℂ, AnalyticAt ℂ f 0 ∧
      (f : Germ (𝓝 (0 : ℂ × ℂ)) ℂ) = planePolynomial p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨f, hf, he⟩ := hp
    obtain ⟨g, hg, hge⟩ := hq
    refine ⟨f + g, hf.add hg, ?_⟩
    change (f : Germ (𝓝 (0 : ℂ × ℂ)) ℂ) + (g : Germ (𝓝 (0 : ℂ × ℂ)) ℂ) = _
    rw [he, hge, map_add]
  | monomial n a =>
    have hcomp : AnalyticAt ℂ (fun z : ℂ × ℂ => a.representative z.1) 0 :=
      a.representative_analytic.comp_of_eq
        (show AnalyticAt ℂ Prod.fst (0 : ℂ × ℂ) from analyticAt_fst) rfl
    refine ⟨fun z => a.representative z.1 * z.2 ^ n,
      hcomp.mul (analyticAt_snd.pow n), ?_⟩
    change _ = Polynomial.eval₂ toPlane _ (monomial n a)
    rw [Polynomial.eval₂_monomial]
    change ((fun z : ℂ × ℂ => a.representative z.1) : Germ (𝓝 (0 : ℂ × ℂ)) ℂ) *
      ((fun z : ℂ × ℂ => z.2) : Germ (𝓝 (0 : ℂ × ℂ)) ℂ) ^ n = _
    congr 1
    change _ = a.val.compTendsto (fun z : ℂ × ℂ => z.1)
      (show Tendsto (fun z : ℂ × ℂ => z.1) (𝓝 (0 : ℂ × ℂ)) (𝓝 (0 : ℂ)) from continuous_fst.continuousAt)
    rw [← a.representative_germ]
    rfl

theorem planePolynomial_value (p : AnalyticCoefficientGerm[X]) :
    Germ.value (planePolynomial p) = (p.map value).eval 0 := by
  have he : Germ.valueRingHom.comp planePolynomial = Polynomial.eval₂RingHom value 0 := by
    ext a
    · obtain ⟨f, hf, he⟩ := a.property
      simp only [RingHom.comp_apply, planePolynomial, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change Germ.value (a.val.compTendsto (fun z : ℂ × ℂ => z.1)
        (show Tendsto (fun z : ℂ × ℂ => z.1) (𝓝 (0 : ℂ × ℂ)) (𝓝 (0 : ℂ)) from continuous_fst.continuousAt)) = Germ.value a.val
      rw [← he]
      rfl
    · simp only [RingHom.comp_apply, planePolynomial, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      rfl
  rw [Polynomial.eval_map]
  calc
    Germ.value (planePolynomial p) = (Germ.valueRingHom.comp planePolynomial) p := rfl
    _ = (Polynomial.eval₂RingHom value 0) p := congrArg (fun h : AnalyticCoefficientGerm[X] →+* ℂ => h p) he
    _ = Polynomial.eval₂ value 0 p := by rw [Polynomial.coe_eval₂RingHom]

theorem square_factor_value_ne_zero (p q : AnalyticCoefficientGerm[X])
    (s : ℂ × ℂ → ℂ) (hs : planePolynomial p = (s : Germ (𝓝 (0 : ℂ × ℂ)) ℂ))
    (hred : NoRepeatedAnalyticFactorAt s 0) (hd : q * q ∣ p) :
    (q.map value).eval 0 ≠ 0 := by
  obtain ⟨r, hr⟩ := hd
  obtain ⟨g, hg, hge⟩ := planePolynomial_representative q
  obtain ⟨h, hh, hhe⟩ := planePolynomial_representative r
  have hfactor : s =ᶠ[𝓝 (0 : ℂ × ℂ)] fun z => g z ^ 2 * h z := by
    apply Germ.coe_eq.mp
    rw [← hs, hr, map_mul, map_mul, ← hge, ← hhe]
    change _ = (g : Germ (𝓝 (0 : ℂ × ℂ)) ℂ) ^ 2 * (h : Germ (𝓝 (0 : ℂ × ℂ)) ℂ)
    ring
  have hn := hred g h hg hh hfactor
  have he : g 0 = (q.map value).eval 0 := by
    exact (congrArg Germ.value hge).trans (planePolynomial_value q)
  rwa [he] at hn

theorem no_monic_square_factor_of_reduced (p : AnalyticCoefficientGerm[X])
    (k : ℕ) (hcentral : p.map value = X ^ k)
    (s : ℂ × ℂ → ℂ) (hs : planePolynomial p = (s : Germ (𝓝 (0 : ℂ × ℂ)) ℂ))
    (hred : NoRepeatedAnalyticFactorAt s 0)
    (q : AnalyticCoefficientGerm[X]) (hq : q.Monic) (hd : q * q ∣ p) : q = 1 := by
  have hn := square_factor_value_ne_zero p q s hs hred hd
  by_contra hq1
  have hdeg : 0 < (q.map value).natDegree := by
    rw [hq.natDegree_map]
    exact Nat.pos_of_ne_zero (fun h => hq1 (hq.natDegree_eq_zero.mp h))
  obtain ⟨a, ha⟩ := Complex.exists_root (Polynomial.natDegree_pos_iff_degree_pos.mp hdeg)
  change (q.map value).eval a = 0 at ha
  obtain ⟨r, hr⟩ := Polynomial.map_dvd value ((dvd_mul_right q q).trans hd)
  have hz : a ^ k = 0 := by
    have he := congrArg (Polynomial.eval a) hr
    rw [hcentral] at he
    simpa only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, ha, zero_mul] using he
  have ha0 : a = 0 := eq_zero_of_pow_eq_zero hz
  exact hn (by simpa only [Polynomial.IsRoot, ha0] using ha)

/-- The analytic factor bridge and the general Gauss/separability argument
compose. Integral closedness remains an explicit ring hypothesis here; it is
not registered as proved, nor silently added to any manuscript theorem. -/
theorem separable_prepared_germ_fraction
    {K : Type*} [Field K] [CharZero K] [Algebra AnalyticCoefficientGerm K]
    [IsFractionRing AnalyticCoefficientGerm K] [IsIntegrallyClosed AnalyticCoefficientGerm]
    (p : AnalyticCoefficientGerm[X]) (hp : p.Monic)
    (k : ℕ) (hcentral : p.map value = X ^ k)
    (s : ℂ × ℂ → ℂ) (hs : planePolynomial p = (s : Germ (𝓝 (0 : ℂ × ℂ)) ℂ))
    (hred : NoRepeatedAnalyticFactorAt s 0) :
    (p.map (algebraMap AnalyticCoefficientGerm K)).Separable :=
  separable_fraction_of_no_monic_square_factor p hp
    (no_monic_square_factor_of_reduced p k hcentral s hs hred)

theorem prepared_germ_resultant_ne_zero
    {K : Type*} [Field K] [CharZero K] [Algebra AnalyticCoefficientGerm K]
    [IsFractionRing AnalyticCoefficientGerm K] [IsIntegrallyClosed AnalyticCoefficientGerm]
    (p : AnalyticCoefficientGerm[X]) (hp : p.Monic)
    (k : ℕ) (hcentral : p.map value = X ^ k)
    (s : ℂ × ℂ → ℂ) (hs : planePolynomial p = (s : Germ (𝓝 (0 : ℂ × ℂ)) ℂ))
    (hred : NoRepeatedAnalyticFactorAt s 0) : Polynomial.resultant p p.derivative ≠ 0 :=
  resultant_ne_zero_of_separable_fraction p
    (separable_prepared_germ_fraction (K := K) p hp k hcentral s hs hred)

end AnalyticCoefficientGerm
end
end Ueda.Extension
