module
public import UedaTypeLinearization.Background.AnalyticPlaneCoordinates
public import UedaTypeLinearization.Background.FiniteCoefficientPolynomial

/-! Finite coefficient representatives and faithfulness of the actual analytic
polynomial-to-plane-germ map. -/
@[expose] public section
open Set Filter Metric Polynomial
open scoped Topology BigOperators
namespace Ueda.Extension
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem finiteCoefficientPolynomial_coeff {R : Type*} [Semiring R]
    (a : ℕ → R) (n j : ℕ) :
    (finiteCoefficientPolynomial a n).coeff j = if j < n then a j else 0 := by
  classical
  induction n with
  | zero => simp [finiteCoefficientPolynomial]
  | succ n ih =>
    rw [finiteCoefficientPolynomial, coeff_add, ih, coeff_C_mul_X_pow]
    by_cases hj : j = n
    · subst j; simp
    · by_cases hlt : j < n <;> simp [hj, Ne.symm hj, hlt, show (j < n + 1) ↔ j < n by omega]

theorem finiteCoefficientPolynomial_coeff_eq {R : Type*} [Semiring R]
    (p : R[X]) (N : ℕ) (hN : p.degree < (N : WithBot ℕ)) :
    finiteCoefficientPolynomial p.coeff N = p := by
  ext j
  rw [finiteCoefficientPolynomial_coeff]
  split_ifs with hj
  · rfl
  · exact (coeff_eq_zero_of_degree_lt (hN.trans_le (by exact_mod_cast Nat.le_of_not_gt hj))).symm

namespace AnalyticPlaneGerm

def coefficientFunction (p : AnalyticCoefficientGerm[X]) (x : ℂ) (i : ℕ) : ℂ :=
  (p.coeff i).representative x

def polynomialFunction (p : AnalyticCoefficientGerm[X]) (N : ℕ) (z : ℂ × ℂ) : ℂ :=
  (coefficientPolynomial (coefficientFunction p) N z.1).eval z.2

theorem polynomialFunction_analytic (p : AnalyticCoefficientGerm[X]) (N : ℕ) :
    AnalyticAt ℂ (polynomialFunction p N) 0 := by
  have hterm (i : ℕ) : AnalyticAt ℂ
      (fun z : ℂ × ℂ => (p.coeff i).representative z.1 * z.2 ^ i) 0 :=
    ((p.coeff i).representative_analytic.comp_of_eq
      (show AnalyticAt ℂ Prod.fst (0 : ℂ × ℂ) from analyticAt_fst) rfl).mul
      (analyticAt_snd.pow i)
  have hsum := Finset.analyticAt_sum (Finset.range N) (fun i _ => hterm i)
  convert hsum using 1
  funext z
  simpa only [Finset.sum_apply, polynomialFunction, coefficientFunction] using
    (coefficientPolynomial_eval_sum (coefficientFunction p) N z.1 z.2)

theorem polynomialFunction_germ (p : AnalyticCoefficientGerm[X]) (N : ℕ)
    (hN : p.degree < (N : WithBot ℕ)) :
    ofFun (polynomialFunction p N) (polynomialFunction_analytic p N) = polynomial p := by
  apply Subtype.ext
  have he := AnalyticCoefficientGerm.finite_polynomial_plane p.coeff (coefficientFunction p) N
    (fun i _ => (p.coeff i).representative_germ.symm)
  rw [finiteCoefficientPolynomial_coeff_eq p N hN] at he
  exact he.symm

theorem polynomialFunction_center (p : AnalyticCoefficientGerm[X]) (N : ℕ)
    (hN : p.degree < (N : WithBot ℕ)) (y : ℂ) :
    polynomialFunction p N (0, y) = (p.map AnalyticCoefficientGerm.value).eval y := by
  have hc (i : ℕ) : coefficientFunction p 0 i = AnalyticCoefficientGerm.value (p.coeff i) :=
    congrArg Germ.value (p.coeff i).representative_germ
  dsimp [polynomialFunction]
  rw [← finiteCoefficientPolynomial_complex, finiteCoefficientPolynomial_congr _ _ N (fun i _ => hc i),
    ← finiteCoefficientPolynomial_map, finiteCoefficientPolynomial_coeff_eq p N hN]

theorem polynomial_eq_zero_iff (p : AnalyticCoefficientGerm[X]) :
    polynomial p = 0 ↔ p = 0 := by
  constructor
  · intro hp
    let N := p.natDegree + 1
    have hN : p.degree < (N : WithBot ℕ) := degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self p.natDegree))
    have he := congrArg Subtype.val ((polynomialFunction_germ p N hN).trans hp)
    have hev : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), polynomialFunction p N z = 0 := Germ.coe_eq.mp he
    obtain ⟨δ, hδ, hv⟩ := Metric.eventually_nhds_iff_ball.mp hev
    have hf (x : ℂ) (hx : x ∈ ball 0 δ) : coefficientPolynomial (coefficientFunction p) N x = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply (infinite_of_mem_nhds (0 : ℂ) (ball_mem_nhds 0 hδ)).mono
      intro y hy
      apply hv (x, y)
      rw [mem_ball, dist_zero_right, Prod.norm_def]
      exact max_lt (mem_ball_zero_iff.mp hx) (mem_ball_zero_iff.mp hy)
    apply Polynomial.ext
    intro i
    by_cases hi : i < N
    · apply Subtype.ext
      rw [← (p.coeff i).representative_germ]
      apply Germ.coe_eq.mpr
      filter_upwards [ball_mem_nhds (0 : ℂ) hδ] with x hx
      have hh := congrArg (fun q : ℂ[X] => q.coeff i) (hf x hx)
      rw [← finiteCoefficientPolynomial_complex, finiteCoefficientPolynomial_coeff] at hh
      simpa only [hi, if_true, coeff_zero, coefficientFunction] using hh
    · exact coeff_eq_zero_of_natDegree_lt (by dsimp [N] at hi; omega)
  · rintro rfl; exact map_zero _

theorem polynomial_injective : Function.Injective polynomial := by
  intro p q hpq
  apply sub_eq_zero.mp
  apply (polynomial_eq_zero_iff _).mp
  rw [map_sub, hpq, sub_self]

end AnalyticPlaneGerm
end
end Ueda.Extension
