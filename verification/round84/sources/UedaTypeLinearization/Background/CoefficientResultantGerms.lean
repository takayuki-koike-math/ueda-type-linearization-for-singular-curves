module
public import UedaTypeLinearization.Background.FiniteCoefficientPolynomial
public import UedaTypeLinearization.Background.AnalyticGermIntegralClosure

/-! Exact transport of finite coefficient families and their fixed-size
resultants to actual analytic coefficient germs. -/
@[expose] public section
open Set Filter Polynomial
open scoped Topology
namespace Ueda.Extension
noncomputable section
set_option backward.isDefEq.respectTransparency false

def functionCoefficientPolynomial (c : ℂ → ℕ → ℂ) (n : ℕ) : (ℂ → ℂ)[X] :=
  finiteCoefficientPolynomial (fun i x => c x i) n

theorem functionCoefficientPolynomial_eval (c : ℂ → ℕ → ℂ) (n : ℕ) (x : ℂ) :
    (functionCoefficientPolynomial c n).map (Pi.evalRingHom (fun _ : ℂ => ℂ) x) =
      coefficientPolynomial c n x := by
  rw [functionCoefficientPolynomial, finiteCoefficientPolynomial_map]
  exact finiteCoefficientPolynomial_complex c n x

theorem functionCoefficientPolynomial_resultant (c : ℂ → ℕ → ℂ) (k : ℕ) :
    Polynomial.resultant (functionCoefficientPolynomial c (k + 1))
      (functionCoefficientPolynomial c (k + 1)).derivative k (k - 1) =
      coefficientResultant c k := by
  funext x
  have he := Polynomial.resultant_map_map
    (functionCoefficientPolynomial c (k + 1))
    (functionCoefficientPolynomial c (k + 1)).derivative k (k - 1)
    (Pi.evalRingHom (fun _ : ℂ => ℂ) x)
  rw [← Polynomial.derivative_map, functionCoefficientPolynomial_eval] at he
  exact he.symm

namespace AnalyticCoefficientGerm

theorem finite_polynomial_germ_map (a : ℕ → AnalyticCoefficientGerm)
    (c : ℂ → ℕ → ℂ) (n : ℕ)
    (ha : ∀ i < n, (a i).val = ((fun x => c x i) : Germ (𝓝 (0 : ℂ)) ℂ)) :
    (finiteCoefficientPolynomial a n).map analyticCoefficientSubring.subtype =
      (functionCoefficientPolynomial c n).map (Germ.coeRingHom (𝓝 (0 : ℂ))) := by
  rw [functionCoefficientPolynomial, finiteCoefficientPolynomial_map, finiteCoefficientPolynomial_map]
  exact finiteCoefficientPolynomial_congr _ _ n ha

theorem finite_polynomial_value_map (a : ℕ → AnalyticCoefficientGerm)
    (c : ℂ → ℕ → ℂ) (n : ℕ)
    (ha : ∀ i < n, (a i).val = ((fun x => c x i) : Germ (𝓝 (0 : ℂ)) ℂ)) :
    (finiteCoefficientPolynomial a n).map value = coefficientPolynomial c n 0 := by
  rw [finiteCoefficientPolynomial_map, ← finiteCoefficientPolynomial_complex c n 0]
  apply finiteCoefficientPolynomial_congr
  intro i hi
  exact congrArg Germ.value (ha i hi)

theorem finite_polynomial_plane (a : ℕ → AnalyticCoefficientGerm)
    (c : ℂ → ℕ → ℂ) (n : ℕ)
    (ha : ∀ i < n, (a i).val = ((fun x => c x i) : Germ (𝓝 (0 : ℂ)) ℂ)) :
    planePolynomial (finiteCoefficientPolynomial a n) =
      ((fun z : ℂ × ℂ => (coefficientPolynomial c n z.1).eval z.2) :
        Germ (𝓝 (0 : ℂ × ℂ)) ℂ) := by
  induction n with
  | zero =>
    simp only [finiteCoefficientPolynomial, map_zero, coefficientPolynomial, Polynomial.eval_zero]
    rfl
  | succ n ih =>
    have hc : toPlane (a n) = ((fun z : ℂ × ℂ => c z.1 n) : Germ (𝓝 (0 : ℂ × ℂ)) ℂ) := by
      change (a n).val.compTendsto (fun z : ℂ × ℂ => z.1)
        (show Tendsto (fun z : ℂ × ℂ => z.1) (𝓝 (0 : ℂ × ℂ)) (𝓝 (0 : ℂ)) from continuous_fst.continuousAt) = _
      rw [ha n (by omega)]
      rfl
    rw [finiteCoefficientPolynomial, map_add, map_mul, map_pow,
      ih (fun i hi => ha i (by omega))]
    have hC : planePolynomial (C (a n)) = toPlane (a n) := by
      simp only [planePolynomial, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    have hX : planePolynomial X = ((fun z : ℂ × ℂ => z.2) : Germ (𝓝 (0 : ℂ × ℂ)) ℂ) := by
      simp only [planePolynomial, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rw [hC, hX, hc]
    apply Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall (fun z => by
      simp only [coefficientPolynomial, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; rfl)

theorem finite_resultant_germ (a : ℕ → AnalyticCoefficientGerm)
    (c : ℂ → ℕ → ℂ) (k : ℕ)
    (ha : ∀ i < k + 1, (a i).val = ((fun x => c x i) : Germ (𝓝 (0 : ℂ)) ℂ)) :
    (Polynomial.resultant (finiteCoefficientPolynomial a (k + 1))
      (finiteCoefficientPolynomial a (k + 1)).derivative k (k - 1)).val =
      (coefficientResultant c k : Germ (𝓝 (0 : ℂ)) ℂ) := by
  have he := congrArg (fun p : (Germ (𝓝 (0 : ℂ)) ℂ)[X] =>
      Polynomial.resultant p p.derivative k (k - 1)) (finite_polynomial_germ_map a c (k + 1) ha)
  rw [Polynomial.derivative_map, Polynomial.derivative_map,
    Polynomial.resultant_map_map, Polynomial.resultant_map_map] at he
  rw [functionCoefficientPolynomial_resultant] at he
  exact he

end AnalyticCoefficientGerm
end
end Ueda.Extension
