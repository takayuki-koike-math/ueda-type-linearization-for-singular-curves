module
public import UedaTypeLinearization.Preparation.CompactShrinking
public import UedaTypeLinearization.Preparation.RegularDirection
public import UedaTypeLinearization.Background.PreparedRegularPuncture

/-! Analytic Weierstrass preparation in a fixed regular direction, obtained
from the contraction construction and the proved one-variable zero factorization. -/
@[expose] public section
open Set Filter Metric Polynomial
open scoped Topology BigOperators
namespace Ueda.Preparation
noncomputable section
open Extension
set_option backward.isDefEq.respectTransparency false

def monicCoefficients (c : ℂ → ℕ → ℂ) (n : ℕ) (x : ℂ) (i : ℕ) : ℂ :=
  if i = n then 1 else c x i

theorem monicCoefficients_eval (c : ℂ → ℕ → ℂ) (n : ℕ) (x y : ℂ) :
    (coefficientPolynomial (monicCoefficients c n) (n + 1) x).eval y =
      y ^ n + ∑ i ∈ Finset.range n, c x i * y ^ i := by
  rw [coefficientPolynomial_eval_sum, Finset.sum_range_succ]
  simp only [monicCoefficients, ite_true, one_mul]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [if_neg (Nat.ne_of_lt (Finset.mem_range.mp hi))]

structure GermPreparation (f : ℂ × ℂ → ℂ) where
  degree : ℕ
  coefficient : ℂ → ℕ → ℂ
  coefficient_analytic : ∀ i, AnalyticAt ℂ (fun x => coefficient x i) 0
  leading_one : ∀ x, coefficient x degree = 1
  lower_zero : ∀ i < degree, coefficient 0 i = 0
  unit : ℂ × ℂ → ℂ
  unit_analytic : AnalyticAt ℂ unit 0
  unit_nonzero : unit 0 ≠ 0
  factorization : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ),
    f z = unit z * (coefficientPolynomial coefficient (degree + 1) z.1).eval z.2

theorem exists_germPreparation (hA : Background.PlaneHolomorphicAnalytic)
    (f : ℂ × ℂ → ℂ) (hf : AnalyticAt ℂ f 0)
    (hn : ¬ ∀ᶠ y in 𝓝 (0 : ℂ), f (0, y) = 0) : Nonempty (GermPreparation f) := by
  have hs : AnalyticAt ℂ (fun y : ℂ => f (0, y)) 0 :=
    hf.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  obtain ⟨n, v, hv, hv0, he⟩ := hs.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  have he' : ∀ᶠ y in 𝓝 (0 : ℂ), f (0, y) = y ^ n * v y := by
    simpa only [sub_zero, smul_eq_mul] using he
  let F : ℂ × ℂ → ℂ := fun z => f z / v z.2
  have hvc : AnalyticAt ℂ (fun z : ℂ × ℂ => v z.2) 0 :=
    hv.comp_of_eq analyticAt_snd rfl
  have hF : AnalyticAt ℂ F 0 := hf.div hvc hv0
  have hc : ∀ᶠ y in 𝓝 (0 : ℂ), F (0, y) = y ^ n := by
    filter_upwards [he', hv.continuousAt.eventually_ne hv0] with y hy hyn
    dsimp [F]
    rw [hy, mul_div_cancel_right₀ _ hyn]
  obtain ⟨q, c, hq, hq0, hca, hcz, hprod⟩ := normalized_preparation_germ hA F hF n hc
  let u : ℂ × ℂ → ℂ := fun z => v z.2 / q z
  have hqn : q 0 ≠ 0 := by rw [hq0]; exact one_ne_zero
  refine ⟨{
    degree := n
    coefficient := monicCoefficients c n
    coefficient_analytic := ?_
    leading_one := by intro x; simp [monicCoefficients]
    lower_zero := ?_
    unit := u
    unit_analytic := hvc.div hq hqn
    unit_nonzero := div_ne_zero hv0 hqn
    factorization := ?_ }⟩
  · intro i
    by_cases hi : i = n
    · simpa only [monicCoefficients, if_pos hi] using
        (show AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) 0 from analyticAt_const)
    · simpa only [monicCoefficients, if_neg hi] using hca i
  · intro i hi
    simp only [monicCoefficients, if_neg (Nat.ne_of_lt hi), hcz i]
  · filter_upwards [hprod, hvc.continuousAt.eventually_ne hv0,
      hq.continuousAt.eventually_ne hqn] with z hz hvz hqz
    rw [monicCoefficients_eval, ← hz]
    dsimp [F, u]
    field_simp

theorem GermPreparation.degree_pos {f : ℂ × ℂ → ℂ} (P : GermPreparation f)
    (hf0 : f 0 = 0) : 0 < P.degree := by
  by_contra! hn
  have hn0 : P.degree = 0 := Nat.eq_zero_of_le_zero hn
  have he := P.factorization.self_of_nhds
  have hp := coefficientPolynomial_central_eval P.coefficient P.degree
    (P.leading_one 0) P.lower_zero (0 : ℂ)
  simp only [hn0, pow_zero] at hp
  have hcoef : (coefficientPolynomial P.coefficient (P.degree + 1) 0).eval 0 = 1 := by
    simpa only [hn0] using hp
  have hu : P.unit 0 = 0 := by
    simpa only [hf0, Prod.fst_zero, Prod.snd_zero, hcoef, mul_one] using he.symm
  exact P.unit_nonzero hu

end
end Ueda.Preparation
