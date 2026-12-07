module
public import UedaTypeLinearization.Normalization.PeriodicDescent
public import UedaTypeLinearization.Normalization.DistinctBranches

/-! Polynomial coefficients of a finite family of holomorphic bounded roots.
All coefficient bounds are derived by the elementary product recurrence. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace Topology
open scoped Topology BigOperators
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false

def rootProduct (f : ℕ → ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ[X] :=
  ∏ k ∈ Finset.range n, (X - C (f k z))

theorem rootProduct_monic (f : ℕ → ℂ → ℂ) (n : ℕ) (z : ℂ) :
    (rootProduct f n z).Monic := monic_prod_X_sub_C _ _

theorem rootProduct_coeff_analytic (f : ℕ → ℂ → ℂ) (n : ℕ) (U : Set ℂ)
    (ha : ∀ k < n, AnalyticOnNhd ℂ (f k) U) (i : ℕ) :
    AnalyticOnNhd ℂ (fun z => (rootProduct f n z).coeff i) U := by
  induction n generalizing i with
  | zero => simpa [rootProduct] using (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ[X]).coeff i) U)
  | succ n ih =>
    have hprev := ih (fun k hk => ha k (by omega))
    intro z hz
    cases i with
    | zero =>
      convert ((hprev 0 z hz).mul (ha n (by omega) z hz)).neg using 1
      ext w
      simp only [rootProduct, Finset.prod_range_succ, mul_sub, coeff_sub, coeff_mul_X_zero,
        coeff_mul_C, zero_sub, Pi.neg_apply, Pi.mul_apply]
    | succ i =>
      convert (hprev i z hz).sub ((hprev (i+1) z hz).mul (ha n (by omega) z hz)) using 1
      ext w
      simp only [rootProduct, Finset.prod_range_succ, mul_sub, coeff_sub, coeff_mul_X,
        coeff_mul_C, Pi.sub_apply, Pi.mul_apply]

theorem rootProduct_coeff_bound (f : ℕ → ℂ → ℂ) (n : ℕ) (z : ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hb : ∀ k < n, ‖f k z‖ ≤ B) (i : ℕ) :
    ‖(rootProduct f n z).coeff i‖ ≤ (1 + B) ^ n := by
  induction n generalizing i with
  | zero => simp [rootProduct, coeff_one]; split_ifs <;> norm_num
  | succ n ih =>
    have hprev := ih (fun k hk => hb k (by omega))
    have hp : 0 ≤ (1+B)^n := pow_nonneg (by positivity) _
    have hmul (j : ℕ) : ‖(rootProduct f n z).coeff j * f n z‖ ≤ (1+B)^n * B := by
      rw [norm_mul]
      exact mul_le_mul (hprev j) (hb n (by omega)) (norm_nonneg _) hp
    cases i with
    | zero =>
      simp only [rootProduct, Finset.prod_range_succ, mul_sub, coeff_sub, coeff_mul_X_zero,
        coeff_mul_C, zero_sub, norm_neg]
      exact (hmul 0).trans (by rw [pow_succ]; nlinarith)
    | succ i =>
      simp only [rootProduct, Finset.prod_range_succ, mul_sub, coeff_sub, coeff_mul_X, coeff_mul_C]
      exact (norm_sub_le _ _).trans ((add_le_add (hprev i) (hmul (i+1))).trans
        (by rw [pow_succ]; nlinarith))

namespace PreparedModel.LogRoot
variable {s : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} {M : PreparedModel s Ω} (R : M.LogRoot)

def orbitRoot (k : ℕ) (z : ℂ) : ℂ := R.function (z + k * expPeriod)
def orbitPolynomial (z : ℂ) : ℂ[X] := rootProduct R.orbitRoot R.period z

theorem orbitRoot_analytic (k : ℕ) : AnalyticOnNhd ℂ (R.orbitRoot k) logDomain := by
  intro z hz
  apply (R.analytic (z + k * expPeriod) ?_).comp (f := fun w : ℂ => w + k * expPeriod)
    (analyticAt_id.add analyticAt_const)
  exact (logShift (k * expPeriod) (by simp [expPeriod]) ⟨z, hz⟩).property

theorem orbitRoot_bound (k : ℕ) (z : logDomain) :
    ‖R.orbitRoot k z.val‖ ≤ M.preparation.fiberRadius / 2 := by
  exact (R.bound (logShift (k * expPeriod) (by simp [expPeriod]) z)).le

theorem orbitPolynomial_coeff_analytic (i : ℕ) :
    AnalyticOnNhd ℂ (fun z => (R.orbitPolynomial z).coeff i) logDomain :=
  rootProduct_coeff_analytic _ _ _ (fun k _ => R.orbitRoot_analytic k) i

theorem orbitPolynomial_coeff_bound (i : ℕ) (z : logDomain) :
    ‖(R.orbitPolynomial z.val).coeff i‖ ≤ (1 + M.preparation.fiberRadius / 2) ^ R.period :=
  rootProduct_coeff_bound _ _ _ _ (half_pos M.preparation.fiberRadius_pos).le
    (fun k _ => R.orbitRoot_bound k z) i

theorem orbitPolynomial_periodic : Function.Periodic R.orbitPolynomial expPeriod := by
  intro z
  let f : ℕ → ℂ[X] := fun k => X - C (R.orbitRoot k z)
  have hshift : R.orbitPolynomial (z + expPeriod) = ∏ k ∈ Finset.range R.period, f (k+1) := by
    unfold orbitPolynomial rootProduct
    apply Finset.prod_congr rfl
    intro k hk
    congr 2
    unfold orbitRoot
    congr 1
    push_cast
    ring
  have hlast : f R.period = f 0 := by
    dsimp only [f, orbitRoot]
    rw [Nat.cast_zero, zero_mul, add_zero]
    exact congrArg (fun a : ℂ => X - C a) (R.function_periodic z)
  apply mul_right_cancel₀ (show f 0 ≠ 0 from X_sub_C_ne_zero _)
  rw [hshift, ← Finset.prod_range_succ', Finset.prod_range_succ, hlast]
  rfl

theorem orbitPolynomial_coeff_periodic (i : ℕ) :
    Function.Periodic (fun z => (R.orbitPolynomial z).coeff i) expPeriod :=
  fun z => congrArg (fun P : ℂ[X] => P.coeff i) (R.orbitPolynomial_periodic z)

def orbitCoefficient (i : ℕ) : ℂ → ℂ := filledDescend (fun z => (R.orbitPolynomial z).coeff i)

theorem orbitCoefficient_analytic (i : ℕ) : AnalyticOnNhd ℂ (R.orbitCoefficient i) (ball 0 1) :=
  filledDescend_analytic (R.orbitPolynomial_coeff_analytic i) (R.orbitPolynomial_coeff_periodic i)
    _ (fun z hz => R.orbitPolynomial_coeff_bound i ⟨z, hz⟩)

theorem orbitCoefficient_eq (i : ℕ) (t : ℂ) (ht : t ≠ 0) :
    R.orbitCoefficient i t = (R.orbitPolynomial (Complex.log t)).coeff i :=
  filledDescend_eq _ t ht

end PreparedModel.LogRoot
end
end Ueda.Normalization
