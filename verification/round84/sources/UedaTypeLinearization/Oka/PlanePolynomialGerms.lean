module
public import UedaTypeLinearization.Oka.UniformPolynomialRelations

/-! Polynomial coefficient germs at a moving base point and analytic plane
germs at a moving point represent the same actual functions after fibre
translation. No formal series ring is substituted. -/
@[expose] public section
open Set Filter Polynomial
open scoped Topology BigOperators Classical
namespace Ueda.Oka
noncomputable section
open Extension
set_option backward.isDefEq.respectTransparency false

def planeGermAt (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ) (hf : AnalyticAt ℂ f p) : AnalyticPlaneGerm :=
  AnalyticPlaneGerm.ofFun (fun z => f (z + p))
    (hf.comp_of_eq (analyticAt_id.add analyticAt_const) (zero_add p))

def constantCoefficient (b : ℂ) : AnalyticCoefficientGerm :=
  AnalyticCoefficientGerm.ofFun (fun _ => b) analyticAt_const

def polynomialFamily {n : ℕ} (c : Fin n → ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  (ofFn n (fun k => c k z.1)).eval z.2

theorem polynomialFamily_eq_sum {n : ℕ} (c : Fin n → ℂ → ℂ) (z : ℂ × ℂ) :
    polynomialFamily c z = ∑ k, c k z.1 * z.2 ^ k.val := by
  simp only [polynomialFamily, ofFn_eq_sum_monomial, eval_finsetSum, eval_monomial]

theorem polynomialFamily_analytic {n : ℕ} (c : Fin n → ℂ → ℂ) (p : ℂ × ℂ)
    (hc : ∀ k, AnalyticAt ℂ (c k) p.1) : AnalyticAt ℂ (polynomialFamily c) p := by
  have ht (k : Fin n) : AnalyticAt ℂ (fun z : ℂ × ℂ => c k z.1 * z.2 ^ k.val) p :=
    ((hc k).comp_of_eq analyticAt_fst rfl).mul (analyticAt_snd.pow k.val)
  convert Finset.analyticAt_sum Finset.univ (fun k _ => ht k) using 1
  funext z
  simp only [Finset.sum_apply, polynomialFamily_eq_sum]

theorem polynomialAt_C (b : AnalyticCoefficientGerm) (a : AnalyticCoefficientGerm) :
    polynomialAt b (C a) = AnalyticPlaneGerm.polynomial (C a) := by
  change AnalyticPlaneGerm.polynomial ((C a).comp (X + C b)) = _
  rw [C_comp]

theorem polynomialAt_X (b : AnalyticCoefficientGerm) :
    polynomialAt b X = AnalyticPlaneGerm.polynomial X + AnalyticPlaneGerm.polynomial (C b) := by
  change AnalyticPlaneGerm.polynomial (X.comp (X + C b)) = _
  rw [X_comp, map_add]

theorem polynomialAt_C_function (b : AnalyticCoefficientGerm) (f : ℂ → ℂ) (a : ℂ)
    (hf : AnalyticAt ℂ f a) :
    (polynomialAt b (C (coefficientGermAt f a hf))).val =
      ((fun z : ℂ × ℂ => f (z.1 + a)) : Germ (𝓝 (0 : ℂ × ℂ)) ℂ) := by
  rw [polynomialAt_C]
  change AnalyticCoefficientGerm.planePolynomial (C (coefficientGermAt f a hf)) = _
  simp only [AnalyticCoefficientGerm.planePolynomial, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  rfl

theorem polynomialAt_X_function (b : ℂ) :
    (polynomialAt (constantCoefficient b) X).val =
      ((fun z : ℂ × ℂ => z.2 + b) : Germ (𝓝 (0 : ℂ × ℂ)) ℂ) := by
  rw [polynomialAt_X]
  change AnalyticCoefficientGerm.planePolynomial X +
    AnalyticCoefficientGerm.planePolynomial (C (constantCoefficient b)) = _
  simp only [AnalyticCoefficientGerm.planePolynomial, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_C, Polynomial.eval₂_X]
  rfl

theorem planeGermAt_polynomialFamily {n : ℕ} (c : Fin n → ℂ → ℂ) (p : ℂ × ℂ)
    (hc : ∀ k, AnalyticAt ℂ (c k) p.1) :
    planeGermAt (polynomialFamily c) p (polynomialFamily_analytic c p hc) =
      polynomialAt (constantCoefficient p.2)
        (ofFn n (fun k => coefficientGermAt (c k) p.1 (hc k))) := by
  rw [ofFn_eq_sum_monomial, map_sum]
  apply Subtype.ext
  rw [show (∑ k : Fin n, polynomialAt (constantCoefficient p.2)
      (monomial k.val (coefficientGermAt (c k) p.1 (hc k)))).val =
    ∑ k : Fin n, (polynomialAt (constantCoefficient p.2)
      (monomial k.val (coefficientGermAt (c k) p.1 (hc k)))).val from
      map_sum analyticPlaneSubring.subtype _ _]
  have ht (k : Fin n) : (polynomialAt (constantCoefficient p.2)
      (monomial k.val (coefficientGermAt (c k) p.1 (hc k)))).val =
      ((fun z : ℂ × ℂ => c k (z.1 + p.1) * (z.2 + p.2) ^ k.val) :
        Germ (𝓝 (0 : ℂ × ℂ)) ℂ) := by
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    change (polynomialAt (constantCoefficient p.2) (C (coefficientGermAt (c k) p.1 (hc k)))).val *
      (polynomialAt (constantCoefficient p.2) X).val ^ k.val = _
    rw [polynomialAt_C_function, polynomialAt_X_function]
    rfl
  simp only [ht]
  change Germ.coeRingHom (𝓝 (0 : ℂ × ℂ)) (fun z => polynomialFamily c (z + p)) =
    ∑ k, Germ.coeRingHom (𝓝 (0 : ℂ × ℂ))
      (fun z => c k (z.1 + p.1) * (z.2 + p.2) ^ k.val)
  rw [← map_sum]
  congr 1
  funext z
  simp only [Finset.sum_apply, polynomialFamily_eq_sum, Prod.fst_add, Prod.snd_add]

end
end Ueda.Oka
