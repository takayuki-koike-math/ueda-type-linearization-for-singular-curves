module

public import Init
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Tactic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.ShrinkingLemma
public import SiegelMajorant.SiegelMajorantTheorem

/-!
# Checked components for Theorem 3.8: single-file distribution

This file contains the complete current component development and its axiom
audit. It reuses the existing Siegel majorant project. It does not yet state
or prove the full complex-geometric Theorem 3.8.

Install this file as `UedaTypeLinearization/Theorem38Batch.lean` in the
separate UedaTypeLinearization project. Run `lake build` from that
project root. Its Lake configuration requires the sibling SiegelMajorant
project; the existing Siegel proof sources remain there.
The modular distribution exports the same declarations: choose this bundle
or the modular Theorem38 entry point for an import graph, never both.

Generated from the maintained component files; see the accompanying status
report for exact verification and remaining mathematical obligations.
-/

/- Component: ScalarSiegelBridge.lean -/

/-!
# The scalar Siegel input for Theorem 3.8

This module addresses only Section 5 of `Theorem_3_8_Lean_Handoff.md`.
It uses the already constructed scalar formal solution. It does not assert
the geometric linearization theorem.

The polynomial reciprocal bound is normalized by replacing `e` with `B * e`
and the numerator parameter `M₀` with `B * M₀`. The denominator parameter `R₀`
is unchanged. This scaling preserves the coefficient recurrence exactly.
-/

open scoped BigOperators

namespace Theorem38

open SiegelMajorant

/-- A polynomial reciprocal bound gives the lower bound required by the
existing Siegel theorem after multiplying the small-divisor sequence by `B`. -/
public theorem scaled_divisor_lower (e : ℕ → ℝ) (B α : ℝ)
    (he : ∀ n : ℕ, 0 < n → 0 < e n) (hB : 0 < B) (hα : 0 ≤ α)
    (hpoly : ∀ n : ℕ, 0 < n → (e n)⁻¹ ≤ B * (n : ℝ) ^ α)
    (n : ℕ) (hn : 0 < n) :
    (2 * (n : ℝ)) ^ (-α) ≤ B * e n := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hx : 0 < 2 * (n : ℝ) := mul_pos zero_lt_two hnR
  have hp : 0 < (2 * (n : ℝ)) ^ α := Real.rpow_pos_of_pos hx α
  have hbase : (n : ℝ) ≤ 2 * (n : ℝ) := by linarith only [hnR]
  have hpow : (n : ℝ) ^ α ≤ (2 * (n : ℝ)) ^ α :=
    Real.rpow_le_rpow hnR.le hbase hα
  have hrecip : 1 / e n ≤ B * (2 * (n : ℝ)) ^ α := by
    calc
      1 / e n = (e n)⁻¹ := one_div _
      _ ≤ B * (n : ℝ) ^ α := hpoly n hn
      _ ≤ B * (2 * (n : ℝ)) ^ α := mul_le_mul_of_nonneg_left hpow hB.le
  rw [Real.rpow_neg hx.le, ← one_div]
  apply (div_le_iff₀ hp).mpr
  calc
    1 ≤ (B * (2 * (n : ℝ)) ^ α) * e n := (div_le_iff₀ (he n hn)).mp hrecip
    _ = (B * e n) * (2 * (n : ℝ)) ^ α := by ring

/-- Multiplication by a positive scalar preserves the difference inequality. -/
public theorem scaled_divisor_subadditive (e : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hsub : ∀ p q : ℕ, q < p → 0 < q → e (p - q) ≤ e p + e q)
    (p q : ℕ) (hpq : q < p) (hq : 0 < q) :
    B * e (p - q) ≤ B * e p + B * e q := by
  calc
    B * e (p - q) ≤ B * (e p + e q) :=
      mul_le_mul_of_nonneg_left (hsub p q hpq hq) hB
    _ = B * e p + B * e q := mul_add _ _ _

/-- The scalar composition sum is linear in its numerator parameter. -/
public theorem weighted_sum_scale (B M₀ R₀ : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    weightedCoefficientSum (B * M₀) R₀ a n =
      B * weightedCoefficientSum M₀ R₀ a n := by
  unfold weightedCoefficientSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro xs _hx
  ring

/-- Nonnegativity of every coefficient of the constructed scalar solution.
Only positive-index divisors are used in the recurrence. -/
public theorem scalar_coeff_nonneg (e : ℕ → ℝ) (M₀ R₀ : ℝ)
    (he : ∀ n : ℕ, 0 < n → 0 < e n) (hM : 0 ≤ M₀) (hR : 0 ≤ R₀)
    (n : ℕ) : 0 ≤ majorantSolutionSequence e M₀ R₀ n := by
  refine Nat.lt_wfRel.wf.induction
    (C := fun k : ℕ => 0 ≤ majorantSolutionSequence e M₀ R₀ k) n
    (fun k ih => ?_)
  by_cases hk0 : k = 0
  · subst k
    simpa only [majorantSolutionSequence_zero] using (le_refl (0 : ℝ))
  · by_cases hk1 : k = 1
    · subst k
      simpa only [majorantSolutionSequence_one] using (zero_le_one : (0 : ℝ) ≤ 1)
    · have hk : 2 ≤ k := by omega
      rw [majorantSolutionSequence_div e M₀ R₀ k hk]
      apply div_nonneg _ (he (k - 1) (by omega)).le
      unfold weightedCoefficientSum
      apply Finset.sum_nonneg
      intro xs hxs
      have hv : 0 ≤ vertexProduct (majorantSolutionSequence e M₀ R₀) xs := by
        apply spine_vertex_nonneg
        intro j hj
        exact ih j (coefficient_part_lt k xs hxs j hj).2
      exact mul_nonneg (mul_nonneg hM (pow_nonneg hR _)) hv

/-- Coefficientwise comparison of the finite ordered-composition sums.
Only the strictly earlier coefficients occur at degree `n`. -/
public theorem weighted_sum_mono (M₀ R₀ : ℝ) (c a : ℕ → ℝ) (n : ℕ)
    (hM : 0 ≤ M₀) (hR : 0 ≤ R₀)
    (hc : ∀ j < n, 0 ≤ c j) (hca : ∀ j < n, c j ≤ a j) :
    weightedCoefficientSum M₀ R₀ c n ≤ weightedCoefficientSum M₀ R₀ a n := by
  unfold weightedCoefficientSum
  apply Finset.sum_le_sum
  intro xs hxs
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hM (pow_nonneg hR _))
  apply spine_vertex_mono
  · intro j hj
    exact hc j (coefficient_part_lt n xs hxs j hj).2
  · intro j hj
    exact hca j (coefficient_part_lt n xs hxs j hj).2

/-- The scalar recurrence dominates every nonnegative sequence satisfying
the corresponding coefficient inequalities and normalized initial bounds. -/
public theorem scalar_coeff_dominates (e c : ℕ → ℝ) (M₀ R₀ : ℝ)
    (he : ∀ n : ℕ, 0 < n → 0 < e n) (hM : 0 ≤ M₀) (hR : 0 ≤ R₀)
    (hc : ∀ n : ℕ, 0 ≤ c n) (hc0 : c 0 ≤ 0) (hc1 : c 1 ≤ 1)
    (hrec : ∀ n : ℕ, 2 ≤ n →
      e (n - 1) * c n ≤ weightedCoefficientSum M₀ R₀ c n)
    (n : ℕ) : c n ≤ majorantSolutionSequence e M₀ R₀ n := by
  refine Nat.lt_wfRel.wf.induction
    (C := fun k : ℕ => c k ≤ majorantSolutionSequence e M₀ R₀ k) n
    (fun k ih => ?_)
  by_cases hk0 : k = 0
  · subst k
    simpa only [majorantSolutionSequence_zero] using hc0
  · by_cases hk1 : k = 1
    · subst k
      simpa only [majorantSolutionSequence_one] using hc1
    · have hk : 2 ≤ k := by omega
      rw [majorantSolutionSequence_div e M₀ R₀ k hk]
      apply (le_div_iff₀ (he (k - 1) (by omega))).mpr
      calc
        c k * e (k - 1) = e (k - 1) * c k := mul_comm _ _
        _ ≤ weightedCoefficientSum M₀ R₀ c k := hrec k hk
        _ ≤ weightedCoefficientSum M₀ R₀ (majorantSolutionSequence e M₀ R₀) k :=
          weighted_sum_mono M₀ R₀ c (majorantSolutionSequence e M₀ R₀) k
            hM hR (fun j _hj => hc j) (fun j hj => ih j hj)

/-- The original recurrence also holds with scaled divisors and numerator. -/
public theorem scalar_scaled_recurrence (e : ℕ → ℝ) (B M₀ R₀ : ℝ)
    (he : ∀ n : ℕ, 0 < n → 0 < e n) (n : ℕ) (hn : 2 ≤ n) :
    (B * e (n - 1)) * majorantSolutionSequence e M₀ R₀ n =
      weightedCoefficientSum (B * M₀) R₀ (majorantSolutionSequence e M₀ R₀) n := by
  rw [weighted_sum_scale]
  calc
    (B * e (n - 1)) * majorantSolutionSequence e M₀ R₀ n =
        B * (e (n - 1) * majorantSolutionSequence e M₀ R₀ n) := by ring
    _ = B * weightedCoefficientSum M₀ R₀ (majorantSolutionSequence e M₀ R₀) n := by
      rw [majorantSolutionSequence_eq e M₀ R₀ he n hn]

/-- An explicit exponential coefficient bound under the handoff's hypotheses. -/
public theorem scalar_coeff_exp_bound (e : ℕ → ℝ) (B α M₀ R₀ : ℝ)
    (he : ∀ n : ℕ, 0 < n → 0 < e n)
    (hpoly : ∀ n : ℕ, 0 < n → (e n)⁻¹ ≤ B * (n : ℝ) ^ α)
    (hsub : ∀ p q : ℕ, q < p → 0 < q → e (p - q) ≤ e p + e q)
    (hB : 0 < B) (hα : 0 < α) (hM : 0 < M₀) (hR : 0 < R₀)
    (n : ℕ) (hn : 0 < n) :
    majorantSolutionSequence e M₀ R₀ n ≤
      (8 * majorantN2 α * max 1 (max (B * M₀) R₀)) ^ n := by
  apply general_coeff_exp_bound (fun j => B * e j)
    (majorantSolutionSequence e M₀ R₀) α (B * M₀) R₀
    (fun j hj => mul_pos hB (he j hj))
    (scaled_divisor_lower e B α he hB hα.le hpoly)
    (scaled_divisor_subadditive e B hB.le hsub)
    hα (mul_pos hB hM) hR
    (fun j _hj => scalar_coeff_nonneg e M₀ R₀ he hM.le hR.le j)
    (majorantSolutionSequence_one e M₀ R₀)
    (fun k hk => (scalar_scaled_recurrence e B M₀ R₀ he k hk).le) n hn

/-- Positive-radius summability of the same scalar solution, with the
polynomial reciprocal bound used by Theorem 3.8. -/
public theorem scalar_coeff_summable (e : ℕ → ℝ) (B α M₀ R₀ : ℝ)
    (he : ∀ n : ℕ, 0 < n → 0 < e n)
    (hpoly : ∀ n : ℕ, 0 < n → (e n)⁻¹ ≤ B * (n : ℝ) ^ α)
    (hsub : ∀ p q : ℕ, q < p → 0 < q → e (p - q) ≤ e p + e q)
    (hB : 0 < B) (hα : 0 < α) (hM : 0 < M₀) (hR : 0 < R₀) :
    ∃ ρ : ℝ, 0 < ρ ∧
      Summable (fun n : ℕ => majorantSolutionSequence e M₀ R₀ n * ρ ^ n) := by
  exact general_coeff_summable (fun j => B * e j)
    (majorantSolutionSequence e M₀ R₀) α (B * M₀) R₀
    (fun j hj => mul_pos hB (he j hj))
    (scaled_divisor_lower e B α he hB hα.le hpoly)
    (scaled_divisor_subadditive e B hB.le hsub)
    hα (mul_pos hB hM) hR
    (majorantSolutionSequence_zero e M₀ R₀)
    (fun j _hj => scalar_coeff_nonneg e M₀ R₀ he hM.le hR.le j)
    (majorantSolutionSequence_one e M₀ R₀)
    (fun k hk => (scalar_scaled_recurrence e B M₀ R₀ he k hk).le)

/-- Section 5 of the handoff: a normalized nonnegative formal scalar
solution, its convergence, and uniqueness among all normalized real formal
solutions. The geometric corrections of Theorem 3.8 are not assumed here. -/
public theorem scalar_majorant_exists (e : ℕ → ℝ) (B α M₀ R₀ : ℝ)
    (he : ∀ n : ℕ, 0 < n → 0 < e n)
    (hpoly : ∀ n : ℕ, 0 < n → (e n)⁻¹ ≤ B * (n : ℝ) ^ α)
    (hsub : ∀ p q : ℕ, q < p → 0 < q → e (p - q) ≤ e p + e q)
    (hB : 0 < B) (hα : 0 < α) (hM : 0 < M₀) (hR : 0 < R₀) :
    ∃ A : PowerSeries ℝ,
      PowerSeries.coeff 0 A = 0 ∧ PowerSeries.coeff 1 A = 1 ∧
      (∀ n : ℕ, 0 ≤ PowerSeries.coeff n A) ∧
      formalMajorantLHS e A =
        PowerSeries.C M₀ * (A ^ 2 * (1 - PowerSeries.C R₀ * A)⁻¹) ∧
      (∃ ρ : ℝ, 0 < ρ ∧ Summable (fun n : ℕ => PowerSeries.coeff n A * ρ ^ n)) ∧
      (∀ Q : PowerSeries ℝ, PowerSeries.coeff 0 Q = 0 → PowerSeries.coeff 1 Q = 1 →
        formalMajorantLHS e Q =
          PowerSeries.C M₀ * (Q ^ 2 * (1 - PowerSeries.C R₀ * Q)⁻¹) → Q = A) := by
  obtain ⟨h0, h1, hA⟩ := formalMajorantSolution_spec e M₀ R₀ he
  refine ⟨formalMajorantSolution e M₀ R₀, h0, h1, ?_, hA, ?_, ?_⟩
  · intro n
    rw [formalMajorantSolution_coeff]
    exact scalar_coeff_nonneg e M₀ R₀ he hM.le hR.le n
  · obtain ⟨ρ, hρ, hs⟩ := scalar_coeff_summable e B α M₀ R₀ he hpoly hsub hB hα hM hR
    refine ⟨ρ, hρ, ?_⟩
    simpa only [formalMajorantSolution_coeff] using hs
  · intro Q hQ0 hQ1 hQ
    exact formalMajorantSolution_unique e M₀ R₀ he Q hQ0 hQ1 hQ

end Theorem38

/- Component: ScalarDerivativeBounds.lean -/

/-!
# A small derivative majorant radius

This is the scalar analytic estimate required in Section 8.1 of the handoff.
It constructs a positive radius at which the nonlinear derivative majorant
has sum less than `1 / 2`. The sum is indexed by `n + 2`, so the constant and
linear terms are excluded explicitly. No multivariable inverse theorem or
geometric linearization is asserted in this file.
-/

open scoped BigOperators

namespace Theorem38

open SiegelMajorant

/-- An exponential coefficient bound gives a common radius at which both the
series and its nonlinear derivative majorant converge, and the latter has
sum strictly below `1 / 2`. A witness is `1 / (32 * D ^ 2)`. -/
public theorem exponential_derivative_small_radius (c : ℕ → ℝ) (D : ℝ)
    (hD : 1 ≤ D) (hc : ∀ n : ℕ, 0 ≤ c n) (hbound : ∀ n : ℕ, c n ≤ D ^ n) :
    ∃ τ : ℝ, 0 < τ ∧
      Summable (fun n : ℕ => c n * τ ^ n) ∧
      Summable (fun n : ℕ => ((n + 2 : ℕ) : ℝ) * c (n + 2) * τ ^ (n + 1)) ∧
      (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * c (n + 2) * τ ^ (n + 1)) < 1 / 2 := by
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD
  let τ : ℝ := 1 / (32 * D ^ 2)
  have hτ : 0 < τ := div_pos zero_lt_one (mul_pos (by norm_num) (pow_pos hDpos _))
  have hscale : 4 * D ^ 2 * τ = 1 / 8 := by
    dsimp [τ]
    field_simp [hDpos.ne']; ring
  have hsq : D ≤ D ^ 2 := by nlinarith only [hD]
  have hscaled : D * τ ≤ D ^ 2 * τ := mul_le_mul_of_nonneg_right hsq hτ.le
  have hratio : 2 * D * τ ≤ 1 / 2 := by nlinarith only [hscaled, hscale]
  have hratio0 : 0 ≤ 2 * D * τ := mul_nonneg (mul_nonneg zero_le_two hDpos.le) hτ.le
  have hratio' : D * τ ≤ 1 / 2 := by nlinarith only [hscaled, hscale]
  have hratio0' : 0 ≤ D * τ := mul_nonneg hDpos.le hτ.le
  have hcoeff : Summable (fun n : ℕ => c n * τ ^ n) := by
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (hc n) (pow_nonneg hτ.le n)) ?_ summable_geometric_two
    intro n
    calc
      c n * τ ^ n ≤ D ^ n * τ ^ n :=
        mul_le_mul_of_nonneg_right (hbound n) (pow_nonneg hτ.le n)
      _ = (D * τ) ^ n := (mul_pow D τ n).symm
      _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ hratio0' hratio' n
  have hnonneg : ∀ n : ℕ,
      0 ≤ ((n + 2 : ℕ) : ℝ) * c (n + 2) * τ ^ (n + 1) := by
    intro n
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc _)) (pow_nonneg hτ.le _)
  have hdom : ∀ n : ℕ,
      ((n + 2 : ℕ) : ℝ) * c (n + 2) * τ ^ (n + 1) ≤
        (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ n := by
    intro n
    have hnNat : n + 2 ≤ 2 ^ (n + 2) := (Nat.lt_two_pow_self).le
    have hn : ((n + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by exact_mod_cast hnNat
    calc
      ((n + 2 : ℕ) : ℝ) * c (n + 2) * τ ^ (n + 1) ≤
          (2 : ℝ) ^ (n + 2) * D ^ (n + 2) * τ ^ (n + 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hn (hbound _) (hc _) (pow_nonneg zero_le_two _))
          (pow_nonneg hτ.le _)
      _ = (4 * D ^ 2 * τ) * (2 * D * τ) ^ n := by
        simp only [pow_add, mul_pow, pow_one]
        ring
      _ = (1 / 8 : ℝ) * (2 * D * τ) ^ n := by rw [hscale]
      _ ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hratio0 hratio n) (by norm_num)
  have hg : Summable (fun n : ℕ => (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ n) :=
    summable_geometric_two.mul_left (1 / 8)
  have hs : Summable
      (fun n : ℕ => ((n + 2 : ℕ) : ℝ) * c (n + 2) * τ ^ (n + 1)) :=
    Summable.of_nonneg_of_le hnonneg hdom hg
  refine ⟨τ, hτ, hcoeff, hs, ?_⟩
  calc
    (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * c (n + 2) * τ ^ (n + 1)) ≤
        ∑' n : ℕ, (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ n := hs.tsum_le_tsum hdom hg
    _ = 1 / 4 := by
      rw [summable_geometric_two.tsum_mul_left, tsum_geometric_two]
      norm_num
    _ < (1 / 2 : ℝ) := by norm_num

/-- The normalized scalar solution from Section 5 has a positive radius at
which the nonlinear derivative majorant has sum below `1 / 2`. -/
public theorem scalar_derivative_small_radius (e : ℕ → ℝ) (B α M₀ R₀ : ℝ)
    (he : ∀ n : ℕ, 0 < n → 0 < e n)
    (hpoly : ∀ n : ℕ, 0 < n → (e n)⁻¹ ≤ B * (n : ℝ) ^ α)
    (hsub : ∀ p q : ℕ, q < p → 0 < q → e (p - q) ≤ e p + e q)
    (hB : 0 < B) (hα : 0 < α) (hM : 0 < M₀) (hR : 0 < R₀) :
    ∃ τ : ℝ, 0 < τ ∧
      Summable (fun n : ℕ => majorantSolutionSequence e M₀ R₀ n * τ ^ n) ∧
      Summable (fun n : ℕ => ((n + 2 : ℕ) : ℝ) *
        majorantSolutionSequence e M₀ R₀ (n + 2) * τ ^ (n + 1)) ∧
      (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) *
        majorantSolutionSequence e M₀ R₀ (n + 2) * τ ^ (n + 1)) < 1 / 2 := by
  let D : ℝ := 8 * majorantN2 α * max 1 (max (B * M₀) R₀)
  have hN : 0 < majorantN2 α := by
    unfold majorantN2
    exact Real.rpow_pos_of_pos zero_lt_two _
  have hK : 0 < max (1 : ℝ) (max (B * M₀) R₀) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hD : 0 < D := mul_pos (mul_pos (by norm_num) hN) hK
  apply exponential_derivative_small_radius
    (majorantSolutionSequence e M₀ R₀) (max 1 D) (le_max_left _ _)
    (scalar_coeff_nonneg e M₀ R₀ he hM.le hR.le)
  intro n
  by_cases hn : n = 0
  · subst n
    simpa only [majorantSolutionSequence_zero, pow_zero] using
      (zero_le_one : (0 : ℝ) ≤ 1)
  · calc
      majorantSolutionSequence e M₀ R₀ n ≤ D ^ n :=
        scalar_coeff_exp_bound e B α M₀ R₀ he hpoly hsub hB hα hM hR n (by omega)
      _ ≤ (max 1 D) ^ n := pow_le_pow_left₀ hD.le (le_max_right _ _) n

end Theorem38

/- Component: FiniteJetInverse.lean -/

/-!
# Finite inverse for a nonlinear polynomial map over a nilpotent ideal

This module is an algebraic part of the Theorem 3.8 project. It is not a
formalization of the complex-geometric theorem. A polynomial is represented by
a finite list of coefficient/variable-word pairs; coefficients may be arbitrary
elements of the ambient commutative ring. No coordinate property for the
generators of the ideal is used.

The main result `nilpotent_polynomial_inverse` proves that `x + H(x) = s` has a
unique solution in an ideal when every monomial of `H` has degree at least two
and the ideal is nilpotent. Application to stalks modulo ideal powers, and the
comparison with the holomorphic coefficient objects used elsewhere in the
project, are separate obligations.
-/

namespace Theorem38

section FiniteContraction

variable {X : Type*}

/-- Explicit finite Picard iteration; no choices of incompatible prefixes. -/
@[expose] public def picard (F : X → X) (x₀ : X) : ℕ → X
  | 0 => x₀
  | n + 1 => F (picard F x₀ n)

/-- A map that raises a finite separating filtration has a unique fixed point.

The hypotheses are purely algebraic relations: degree zero relates every pair,
application of the map increases the degree, and the final degree separates
points. In the ideal application below, the relation is membership of the
difference in a power of the ideal.
-/
public theorem finite_filtration_fixed_point
    (F : X → X) (rel : ℕ → X → X → Prop) (N : ℕ) (x₀ : X)
    (hzero : ∀ x y, rel 0 x y)
    (hstep : ∀ n x y, rel n x y → rel (n + 1) (F x) (F y))
    (hsep : ∀ x y, rel N x y → x = y) :
    ∃! x, F x = x := by
  have hadj : ∀ n, rel n (picard F x₀ (n + 1)) (picard F x₀ n) := by
    intro n
    induction n with
    | zero => exact hzero _ _
    | succ n ih => exact hstep n _ _ ih
  have hfixed : F (picard F x₀ N) = picard F x₀ N :=
    hsep _ _ (hadj N)
  refine ⟨picard F x₀ N, hfixed, ?_⟩
  intro y hy
  have hsame : ∀ n, rel n y (picard F x₀ N) := by
    intro n
    induction n with
    | zero => exact hzero _ _
    | succ n ih =>
      have hnext := hstep n y (picard F x₀ N) ih
      rw [hy, hfixed] at hnext
      exact hnext
  exact hsep _ _ (hsame N)

end FiniteContraction

section Polynomials

variable {R : Type*} [CommRing R] {ι : Type*}

/-- Product of the variables in a word. Repeated variables are allowed. -/
@[expose] public def wordValue (x : ι → R) : List ι → R
  | [] => 1
  | i :: w => x i * wordValue x w

/-- Finite polynomial evaluation, with a coefficient and a variable word for
each monomial. This representation allows arbitrary coefficients in `R`. -/
@[expose] public def polynomialValue (p : List (R × List ι)) (x : ι → R) : R :=
  match p with
  | [] => 0
  | (c, w) :: ps => c * wordValue x w + polynomialValue ps x

/-- Every monomial in a nonlinear polynomial has degree at least two. -/
@[expose] public def HasNoLowTerms (p : List (R × List ι)) : Prop :=
  ∀ t ∈ p, 2 ≤ t.2.length

/-- Concatenating monomial lists adds the represented polynomials. -/
public theorem polynomialValue_append (p q : List (R × List ι)) (x : ι → R) :
    polynomialValue (p ++ q) x = polynomialValue p x + polynomialValue q x := by
  induction p with
  | nil => simp [polynomialValue]
  | cons t ps ih =>
    simp only [List.cons_append, polynomialValue, ih]
    ring

/-- A monomial of length `d`, evaluated in `I`, belongs to `I ^ d`. -/
public theorem wordValue_mem_pow (I : Ideal R) (x : ι → R)
    (hx : ∀ i, x i ∈ I) (w : List ι) :
    wordValue x w ∈ I ^ w.length := by
  induction w with
  | nil => simp [wordValue]
  | cons i w ih =>
    have h := Ideal.mul_mem_mul (hx i) ih
    have hp : I * I ^ w.length = I ^ (w.length + 1) := by
      calc
        I * I ^ w.length = I ^ (1 + w.length) := by
          simpa only [pow_one] using (pow_add I 1 w.length).symm
        _ = I ^ (w.length + 1) := by rw [Nat.add_comm 1]
    rw [hp] at h
    simpa [wordValue] using h

/-- If the coordinates differ in order `k`, a monomial of degree `d` differs
in order `k + d - 1`. This includes the zero difference for the empty word. -/
public theorem wordValue_sub_mem_pow (I : Ideal R) (x y : ι → R)
    (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I)
    (k : ℕ) (hk : 1 ≤ k) (hxy : ∀ i, x i - y i ∈ I ^ k)
    (w : List ι) :
    wordValue x w - wordValue y w ∈ I ^ (k + w.length - 1) := by
  induction w with
  | nil => simp [wordValue]
  | cons i w ih =>
    have hfirst : (x i - y i) * wordValue x w ∈ I ^ (k + w.length) := by
      rw [pow_add]
      exact Ideal.mul_mem_mul (hxy i) (wordValue_mem_pow I x hx w)
    have hsecond : y i * (wordValue x w - wordValue y w) ∈
        I ^ (k + w.length) := by
      have h := Ideal.mul_mem_mul (hy i) ih
      have hp : I * I ^ (k + w.length - 1) = I ^ (k + w.length) := by
        calc
          I * I ^ (k + w.length - 1) = I ^ (1 + (k + w.length - 1)) := by
            simpa only [pow_one] using (pow_add I 1 (k + w.length - 1)).symm
          _ = I ^ (k + w.length) := by
            congr 1
            omega
      rw [hp] at h
      exact h
    have hsum := (I ^ (k + w.length)).add_mem hfirst hsecond
    have hidentity :
        (x i - y i) * wordValue x w +
          y i * (wordValue x w - wordValue y w) =
        wordValue x (i :: w) - wordValue y (i :: w) := by
      simp only [wordValue]
      ring
    rw [hidentity] at hsum
    have hexponent : k + (i :: w).length - 1 = k + w.length := by
      simp only [List.length_cons]
      omega
    rw [hexponent]
    exact hsum

/-- All monomials of degree at least `d` take values in `I ^ d`. -/
public theorem polynomialValue_mem_pow (I : Ideal R)
    (p : List (R × List ι)) (d : ℕ) (hp : ∀ t ∈ p, d ≤ t.2.length)
    (x : ι → R) (hx : ∀ i, x i ∈ I) :
    polynomialValue p x ∈ I ^ d := by
  induction p with
  | nil => simp [polynomialValue]
  | cons t ps ih =>
    have ht : d ≤ t.2.length := hp t (by simp)
    have htail : ∀ u ∈ ps, d ≤ u.2.length := by
      intro u hu
      exact hp u (by simp [hu])
    have hw : wordValue x t.2 ∈ I ^ d :=
      Ideal.pow_le_pow_right ht (wordValue_mem_pow I x hx t.2)
    have hc : t.1 * wordValue x t.2 ∈ I ^ d := (I ^ d).mul_mem_left t.1 hw
    simpa [polynomialValue] using (I ^ d).add_mem hc (ih htail)

/-- A polynomial with no terms of degree zero or one maps `I` into `I ^ 2`. -/
public theorem polynomialValue_mem_square (I : Ideal R)
    (p : List (R × List ι)) (hp : HasNoLowTerms p)
    (x : ι → R) (hx : ∀ i, x i ∈ I) :
    polynomialValue p x ∈ I ^ 2 :=
  polynomialValue_mem_pow I p 2 hp x hx

/-- The difference for a polynomial with terms of degree at least `d` has
order at least `k + d - 1`. This is the exact `q + μ - 1` estimate needed when
substituting congruent finite jets into a degree-`μ` correction. -/
public theorem polynomialValue_sub_mem_order (I : Ideal R)
    (p : List (R × List ι)) (d : ℕ) (hp : ∀ t ∈ p, d ≤ t.2.length)
    (x y : ι → R) (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I)
    (k : ℕ) (hk : 1 ≤ k) (hxy : ∀ i, x i - y i ∈ I ^ k) :
    polynomialValue p x - polynomialValue p y ∈ I ^ (k + d - 1) := by
  induction p with
  | nil => simp [polynomialValue]
  | cons t ps ih =>
    have ht : d ≤ t.2.length := hp t (by simp)
    have htail : ∀ u ∈ ps, d ≤ u.2.length := by
      intro u hu
      exact hp u (by simp [hu])
    have hd : k + d - 1 ≤ k + t.2.length - 1 := by omega
    have hw : wordValue x t.2 - wordValue y t.2 ∈ I ^ (k + d - 1) :=
      Ideal.pow_le_pow_right hd (wordValue_sub_mem_pow I x y hx hy k hk hxy t.2)
    have hc : t.1 * (wordValue x t.2 - wordValue y t.2) ∈ I ^ (k + d - 1) :=
      (I ^ (k + d - 1)).mul_mem_left t.1 hw
    have hs := (I ^ (k + d - 1)).add_mem hc (ih htail)
    have hidentity :
        t.1 * (wordValue x t.2 - wordValue y t.2) +
          (polynomialValue ps x - polynomialValue ps y) =
        polynomialValue (t :: ps) x - polynomialValue (t :: ps) y := by
      simp only [polynomialValue]
      ring
    rw [hidentity] at hs
    exact hs

/-- The nonlinear part raises the order of a difference by at least one. -/
public theorem polynomialValue_sub_mem_succ (I : Ideal R)
    (p : List (R × List ι)) (hp : HasNoLowTerms p)
    (x y : ι → R) (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I)
    (k : ℕ) (hk : 1 ≤ k) (hxy : ∀ i, x i - y i ∈ I ^ k) :
    polynomialValue p x - polynomialValue p y ∈ I ^ (k + 1) := by
  simpa using polynomialValue_sub_mem_order I p 2 hp x y hx hy k hk hxy

/-- Vectors whose coordinates belong to an ideal. -/
@[expose] public def IdealVector (I : Ideal R) (ι : Type*) :=
  {x : ι → R // ∀ i, x i ∈ I}

/-- Finite-jet inverse over a nilpotent ideal.

Every coordinate of `H` is a finite polynomial whose terms have degree at least
two. The input vector `s` and the unique output vector `x` lie in `I`. The proof
works over every commutative ring and for every index type; in particular it
does not require the ideal generators to be local coordinates.
-/
public theorem nilpotent_polynomial_inverse (I : Ideal R)
    (H : ι → List (R × List ι)) (hH : ∀ i, HasNoLowTerms (H i))
    (N : ℕ) (hNil : I ^ (N + 1) = ⊥) (s : IdealVector I ι) :
    ∃! x : IdealVector I ι,
      ∀ i, x.1 i + polynomialValue (H i) x.1 = s.1 i := by
  let F : IdealVector I ι → IdealVector I ι := fun x =>
    ⟨fun i => s.1 i - polynomialValue (H i) x.1, by
      intro i
      apply I.sub_mem (s.2 i)
      exact Ideal.pow_le_self (by decide : (2 : ℕ) ≠ 0)
        (polynomialValue_mem_square I (H i) (hH i) x.1 x.2)⟩
  let rel : ℕ → IdealVector I ι → IdealVector I ι → Prop :=
    fun n x y => ∀ i, x.1 i - y.1 i ∈ I ^ (n + 1)
  have hzero : ∀ x y, rel 0 x y := by
    intro x y i
    simpa [pow_one] using I.sub_mem (x.2 i) (y.2 i)
  have hstep : ∀ n x y, rel n x y → rel (n + 1) (F x) (F y) := by
    intro n x y hxy i
    have hd := polynomialValue_sub_mem_succ I (H i) (hH i)
      x.1 y.1 x.2 y.2 (n + 1) (by omega) hxy
    have hneg := (I ^ (n + 1 + 1)).neg_mem hd
    change (s.1 i - polynomialValue (H i) x.1) -
      (s.1 i - polynomialValue (H i) y.1) ∈ I ^ (n + 1 + 1)
    have heq :
        (s.1 i - polynomialValue (H i) x.1) -
          (s.1 i - polynomialValue (H i) y.1) =
        -(polynomialValue (H i) x.1 - polynomialValue (H i) y.1) := by ring
    rw [heq]
    exact hneg
  have hsep : ∀ x y, rel N x y → x = y := by
    intro x y hxy
    apply Subtype.ext
    funext i
    apply sub_eq_zero.mp
    have hi := hxy i
    simpa [hNil] using hi
  obtain ⟨x, hx, huniq⟩ :=
    finite_filtration_fixed_point F rel N s hzero hstep hsep
  refine ⟨x, ?_, ?_⟩
  · intro i
    have hi := congrArg (fun y : IdealVector I ι => y.1 i) hx
    change s.1 i - polynomialValue (H i) x.1 = x.1 i at hi
    rw [← hi]
    exact sub_add_cancel _ _
  · intro y hy
    apply huniq y
    apply Subtype.ext
    funext i
    change s.1 i - polynomialValue (H i) y.1 = y.1 i
    rw [← hy i]
    exact add_sub_cancel_right _ _

/-- Any inverse of a nonlinear map is the identity modulo `I ^ 2`. -/
public theorem polynomial_inverse_first_order (I : Ideal R)
    (H : ι → List (R × List ι)) (hH : ∀ i, HasNoLowTerms (H i))
    (x s : ι → R) (hx : ∀ i, x i ∈ I)
    (heq : ∀ i, x i + polynomialValue (H i) x = s i) :
    ∀ i, x i - s i ∈ I ^ 2 := by
  intro i
  have h := (I ^ 2).neg_mem (polynomialValue_mem_square I (H i) (hH i) x hx)
  have hid : x i - s i = -polynomialValue (H i) x := by
    rw [← heq i]
    ring
  rw [hid]
  exact h

/-- Altering the nonlinear map in order `m` leaves every inverse unchanged
modulo `I ^ m`. This is the compatibility of finite inverses with high-order
additions, without assuming any coordinate system for the ideal. -/
public theorem polynomial_inverse_stable (I : Ideal R)
    (H H' : ι → List (R × List ι)) (hH : ∀ i, HasNoLowTerms (H i))
    (m : ℕ) (hm : 1 ≤ m)
    (hpert : ∀ z : ι → R, (∀ i, z i ∈ I) →
      ∀ i, polynomialValue (H i) z - polynomialValue (H' i) z ∈ I ^ m)
    (x y s : ι → R) (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I)
    (heqx : ∀ i, x i + polynomialValue (H i) x = s i)
    (heqy : ∀ i, y i + polynomialValue (H' i) y = s i) :
    ∀ i, x i - y i ∈ I ^ m := by
  have horder : ∀ n, n + 1 ≤ m → ∀ i, x i - y i ∈ I ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro _ i
      simpa using I.sub_mem (hx i) (hy i)
    | succ n ih =>
      intro hn i
      have hd := polynomialValue_sub_mem_succ I (H i) (hH i)
        x y hx hy (n + 1) (by omega) (ih (by omega))
      have hp : polynomialValue (H i) y - polynomialValue (H' i) y ∈
          I ^ (n + 1 + 1) := Ideal.pow_le_pow_right hn (hpert y hy i)
      have hs := (I ^ (n + 1 + 1)).neg_mem ((I ^ (n + 1 + 1)).add_mem hd hp)
      have hix : x i = s i - polynomialValue (H i) x :=
        eq_sub_iff_add_eq.mpr (heqx i)
      have hiy : y i = s i - polynomialValue (H' i) y :=
        eq_sub_iff_add_eq.mpr (heqy i)
      have hid : x i - y i =
          -((polynomialValue (H i) x - polynomialValue (H i) y) +
            (polynomialValue (H i) y - polynomialValue (H' i) y)) := by
        rw [hix, hiy]
        ring
      rw [hid]
      exact hs
  have h := horder (m - 1) (by omega)
  have hm' : m - 1 + 1 = m := by omega
  rwa [hm'] at h

/-- In particular, adding terms of degree at least `m` does not change the
inverse through degree `m - 1`. The perturbation condition is established from
the displayed degrees of the added monomials. -/
public theorem polynomial_high_order_inverse_stable (I : Ideal R)
    (H Q : ι → List (R × List ι)) (hH : ∀ i, HasNoLowTerms (H i))
    (m : ℕ) (hm : 1 ≤ m) (hQ : ∀ i t, t ∈ Q i → m ≤ t.2.length)
    (x y s : ι → R) (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I)
    (heqx : ∀ i, x i + polynomialValue (H i) x = s i)
    (heqy : ∀ i, y i + polynomialValue (H i ++ Q i) y = s i) :
    ∀ i, x i - y i ∈ I ^ m := by
  apply polynomial_inverse_stable I H (fun i => H i ++ Q i) hH m hm
    ?_ x y s hx hy heqx heqy
  intro z hz i
  have hmem := (I ^ m).neg_mem (polynomialValue_mem_pow I (Q i) m (hQ i) z hz)
  have heq : polynomialValue (H i) z - polynomialValue (H i ++ Q i) z =
      -polynomialValue (Q i) z := by
    rw [polynomialValue_append]
    ring
  rw [heq]
  exact hmem

/-- The image of `I` in the quotient that retains terms through degree `N`. -/
@[expose] public def jetIdeal (I : Ideal R) (N : ℕ) :
    Ideal (R ⧸ I ^ (N + 1)) :=
  I.map (Ideal.Quotient.mk (I ^ (N + 1)))

/-- Nilpotence in a finite jet quotient is proved from the quotient construction. -/
public theorem jetIdeal_pow (I : Ideal R) (N : ℕ) :
    jetIdeal I N ^ (N + 1) = ⊥ := by
  unfold jetIdeal
  rw [← Ideal.map_pow, Ideal.map_quotient_self]

/-- Concrete finite-jet inverse in `R / I^(N+1)`.

The coefficient ring is the quotient itself, so coefficients may depend on
ambient germs. There is no assumption of a retraction or of a smooth centre.
-/
public theorem quotient_polynomial_inverse (I : Ideal R) (N : ℕ)
    (H : ι → List ((R ⧸ I ^ (N + 1)) × List ι))
    (hH : ∀ i, HasNoLowTerms (H i)) (s : IdealVector (jetIdeal I N) ι) :
    ∃! x : IdealVector (jetIdeal I N) ι,
      ∀ i, x.1 i + polynomialValue (H i) x.1 = s.1 i := by
  exact nilpotent_polynomial_inverse (jetIdeal I N) H hH N (jetIdeal_pow I N) s

end Polynomials

end Theorem38

/- Component: FiniteJetResidual.lean -/

/-!
# Uniqueness of approximate finite inverses

If two vectors in an ideal solve the same nonlinear polynomial equation
modulo an ideal power, they agree modulo that power. The nonlinear terms
raise the order of a difference, so no nilpotence or separation assumption
on the ambient ideal is needed.

This is an algebraic bridge for comparing analytic solutions with finite
jets. Showing that the analytic remainder belongs to the required ideal
power is a separate obligation.
-/

namespace Theorem38

variable {R ι : Type*} [CommRing R]

/-- Two approximate inverses of the same nonlinear map have the same jet. -/
public theorem approximate_inverse_unique
    (I : Ideal R)
    (H : ι → List (R × List ι))
    (hH : ∀ i, HasNoLowTerms (H i))
    (m : ℕ) (hm : 1 ≤ m)
    (x y s : ι → R)
    (hx : ∀ i, x i ∈ I)
    (hy : ∀ i, y i ∈ I)
    (hX : ∀ i,
      x i + polynomialValue (H i) x - s i ∈ I ^ m)
    (hY : ∀ i,
      y i + polynomialValue (H i) y - s i ∈ I ^ m) :
    ∀ i, x i - y i ∈ I ^ m := by
  have horder :
      ∀ n, n + 1 ≤ m →
        ∀ i, x i - y i ∈ I ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro _ i
      simpa using I.sub_mem (hx i) (hy i)
    | succ n ih =>
      intro hn i
      have hd :=
        polynomialValue_sub_mem_succ
          I (H i) (hH i)
          x y hx hy (n + 1) (by omega)
          (ih (by omega))
      have hres :=
        (I ^ m).sub_mem (hX i) (hY i)
      have hr :
          (x i + polynomialValue (H i) x - s i) -
            (y i + polynomialValue (H i) y - s i)
            ∈ I ^ (n + 1 + 1) :=
        Ideal.pow_le_pow_right hn hres
      have hid :
          x i - y i =
            ((x i + polynomialValue (H i) x - s i) -
              (y i + polynomialValue (H i) y - s i)) -
            (polynomialValue (H i) x -
              polynomialValue (H i) y) := by
        ring
      rw [hid]
      exact (I ^ (n + 1 + 1)).sub_mem hr hd
  have h := horder (m - 1) (by omega)
  have hm' : m - 1 + 1 = m := by omega
  rwa [hm'] at h

end Theorem38

/- Component: MvPolynomialJetBridge.lean -/

/-!
# Multivariate polynomials and finite ideal jets

This file connects the finite-word polynomial representation used for the
inverse construction with mathlib's `MvPolynomial`. Every multivariate
polynomial is represented by its finite support, and its multi-indices are
expanded into variable words. Both evaluation and the minimum total degree
are preserved. The ideal-order and inverse theorems therefore apply to
actual multivariate polynomials with arbitrary coefficients.

This is not yet the correspondence with the Fischer norm or with holomorphic
coefficient germs.
-/

namespace Theorem38

variable {R ι : Type*} [CommRing R]

/-- A multi-index written as a word, with each variable repeated according
to its exponent. The choice of ordering does not affect evaluation. -/
@[expose] public noncomputable def exponentWord (d : ι →₀ ℕ) : List ι :=
  d.support.toList.flatMap fun i => List.replicate (d i) i

/-- The word representation of the finite support of a multivariate polynomial. -/
@[expose] public noncomputable def polynomialWords
    (p : MvPolynomial ι R) : List (R × List ι) :=
  p.support.toList.map fun d => (p.coeff d, exponentWord d)

private theorem wordValue_append (x : ι → R) (a b : List ι) :
    wordValue x (a ++ b) = wordValue x a * wordValue x b := by
  induction a with
  | nil => simp [wordValue]
  | cons i a ih => simp [wordValue, ih, mul_assoc]

private theorem wordValue_replicate (x : ι → R) (i : ι) (n : ℕ) :
    wordValue x (List.replicate n i) = x i ^ n := by
  induction n with
  | zero => simp [wordValue]
  | succ n ih => simp [List.replicate_succ, wordValue, ih, pow_succ, mul_comm]

private theorem wordValue_flatMap {κ : Type*} (x : ι → R)
    (l : List κ) (f : κ → List ι) :
    wordValue x (l.flatMap f) = (l.map fun a => wordValue x (f a)).prod := by
  induction l with
  | nil => simp [wordValue]
  | cons a l ih => simp [List.flatMap_cons, wordValue_append, ih]

public theorem exponentWord_length (d : ι →₀ ℕ) :
    (exponentWord d).length = d.sum (fun _ n => n) := by
  classical
  simp [exponentWord, List.length_flatMap, Finsupp.sum]

public theorem exponentWord_eval (d : ι →₀ ℕ) (x : ι → R) :
    wordValue x (exponentWord d) = d.prod (fun i n => x i ^ n) := by
  classical
  simp [exponentWord, wordValue_flatMap, wordValue_replicate, Finsupp.prod]

private theorem polynomialValue_eq_sum (p : List (R × List ι)) (x : ι → R) :
    polynomialValue p x = (p.map fun t => t.1 * wordValue x t.2).sum := by
  induction p with
  | nil => simp [polynomialValue]
  | cons t p ih => simp [polynomialValue, ih]

/-- Evaluation of the word encoding is exactly mathlib polynomial evaluation. -/
public theorem polynomialWords_eval (p : MvPolynomial ι R) (x : ι → R) :
    polynomialValue (polynomialWords p) x = MvPolynomial.eval x p := by
  classical
  simp [polynomialWords, polynomialValue_eq_sum, List.map_map,
    exponentWord_eval, MvPolynomial.eval_eq, Finsupp.prod]

/-- A lower bound on the total degree is preserved by the encoding. -/
public theorem polynomialWords_min_degree (p : MvPolynomial ι R) (d : ℕ)
    (hp : ∀ a ∈ p.support, d ≤ a.sum (fun _ n => n)) :
    ∀ t ∈ polynomialWords p, d ≤ t.2.length := by
  classical
  intro t ht
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
  simpa only [exponentWord_length] using hp a (Finset.mem_toList.mp ha)

/-- A polynomial with minimum total degree `d` evaluates in `I ^ d`. -/
public theorem mvPolynomial_eval_mem_pow (I : Ideal R)
    (p : MvPolynomial ι R) (d : ℕ)
    (hp : ∀ a ∈ p.support, d ≤ a.sum (fun _ n => n))
    (x : ι → R) (hx : ∀ i, x i ∈ I) :
    MvPolynomial.eval x p ∈ I ^ d := by
  rw [← polynomialWords_eval]
  exact polynomialValue_mem_pow I (polynomialWords p) d
    (polynomialWords_min_degree p d hp) x hx

/-- Substitution into a polynomial of minimum degree `d` raises the order
of a coordinate difference from `k` to `k + d - 1`. -/
public theorem mvPolynomial_eval_sub_mem_order (I : Ideal R)
    (p : MvPolynomial ι R) (d : ℕ)
    (hp : ∀ a ∈ p.support, d ≤ a.sum (fun _ n => n))
    (x y : ι → R) (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I)
    (k : ℕ) (hk : 1 ≤ k) (hxy : ∀ i, x i - y i ∈ I ^ k) :
    MvPolynomial.eval x p - MvPolynomial.eval y p ∈ I ^ (k + d - 1) := by
  rw [← polynomialWords_eval p x, ← polynomialWords_eval p y]
  exact polynomialValue_sub_mem_order I (polynomialWords p) d
    (polynomialWords_min_degree p d hp) x y hx hy k hk hxy

/-- Unique inverse in a nilpotent ideal for an actual multivariate polynomial
map whose nonlinear part has minimum total degree two. -/
public theorem mvPolynomial_nilpotent_inverse (I : Ideal R)
    (H : ι → MvPolynomial ι R)
    (hH : ∀ i a, a ∈ (H i).support → 2 ≤ a.sum (fun _ n => n))
    (N : ℕ) (hNil : I ^ (N + 1) = ⊥) (s : IdealVector I ι) :
    ∃! x : IdealVector I ι,
      ∀ i, x.1 i + MvPolynomial.eval x.1 (H i) = s.1 i := by
  have h := nilpotent_polynomial_inverse I (fun i => polynomialWords (H i))
    (fun i => polynomialWords_min_degree (H i) 2 (hH i)) N hNil s
  simpa only [polynomialWords_eval] using h

/-- Approximate inverses of a multivariate polynomial map agree through the
same finite order. This includes the comparison of a convergent inverse with
a finite inverse once its analytic tail is known to lie in the ideal power. -/
public theorem mvPolynomial_approximate_inverse_unique (I : Ideal R)
    (H : ι → MvPolynomial ι R)
    (hH : ∀ i a, a ∈ (H i).support → 2 ≤ a.sum (fun _ n => n))
    (m : ℕ) (hm : 1 ≤ m) (x y s : ι → R)
    (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I)
    (hX : ∀ i, x i + MvPolynomial.eval x (H i) - s i ∈ I ^ m)
    (hY : ∀ i, y i + MvPolynomial.eval y (H i) - s i ∈ I ^ m) :
    ∀ i, x i - y i ∈ I ^ m := by
  apply approximate_inverse_unique I (fun i => polynomialWords (H i))
    (fun i => polynomialWords_min_degree (H i) 2 (hH i)) m hm x y s hx hy
  · simpa only [polynomialWords_eval] using hX
  · simpa only [polynomialWords_eval] using hY

end Theorem38

/- Component: FiniteJetCorrectionLaw.lean -/

/-!
# Leading terms of a finite polynomial correction

These algebraic lemmas apply over an arbitrary commutative ring and ideal.
The coefficient ring may therefore be a ring of ambient germs or a finite
thickening. No retraction and no coordinate system for the ideal are used.

`inverse_correction_leading` records the sign of the leading change when a
degree-`q` polynomial is added to the map being inverted.
`finite_jet_correction_law` gives the principal-part identity `g - delta a`
after the two sides of an overlap have been expressed in a common frame.
`polynomial_coefficient_lift_independence` proves that the leading value is
independent of the chosen coefficient lifts modulo the ideal.
These lemmas do not construct the geometric principal part or prove that its
Čech class vanishes; those remain separate obligations for Theorem 3.8.
-/

namespace Theorem38

variable {R : Type*} [CommRing R] {ι : Type*}

/-- Different lifts of the same coefficients modulo `I` give the same leading
value for a polynomial of degree at least `q`. This requires no linear choice
of lifts, and also applies when individual monomials have repeated variables.
-/
public theorem polynomial_coefficient_lift_independence {κ : Type*}
    (I : Ideal R) (p : List (κ × List ι)) (c b : κ → R)
    (q : ℕ) (hp : ∀ t ∈ p, q ≤ t.2.length)
    (hcb : ∀ t ∈ p, c t.1 - b t.1 ∈ I)
    (x : ι → R) (hx : ∀ i, x i ∈ I) :
    polynomialValue (p.map fun t => (c t.1, t.2)) x -
      polynomialValue (p.map fun t => (b t.1, t.2)) x ∈ I ^ (q + 1) := by
  induction p with
  | nil => simp [polynomialValue]
  | cons t ps ih =>
    have hhead : (c t.1 - b t.1) * wordValue x t.2 ∈ I ^ (q + 1) := by
      have hw : wordValue x t.2 ∈ I ^ q :=
        Ideal.pow_le_pow_right (hp t (by simp)) (wordValue_mem_pow I x hx t.2)
      have hmul := Ideal.mul_mem_mul (hcb t (by simp)) hw
      have hpow : I * I ^ q = I ^ (q + 1) := by
        rw [pow_succ, mul_comm]
      rwa [hpow] at hmul
    have htail := ih
      (fun u hu => hp u (by simp [hu]))
      (fun u hu => hcb u (by simp [hu]))
    have hsum := (I ^ (q + 1)).add_mem hhead htail
    have hid :
        polynomialValue ((t :: ps).map fun u => (c u.1, u.2)) x -
          polynomialValue ((t :: ps).map fun u => (b u.1, u.2)) x =
        (c t.1 - b t.1) * wordValue x t.2 +
          (polynomialValue (ps.map fun u => (c u.1, u.2)) x -
            polynomialValue (ps.map fun u => (b u.1, u.2)) x) := by
      simp only [List.map_cons, polynomialValue]
      ring
    rw [hid]
    exact hsum

/-- Adding a correction of degree at least `q` to a nonlinear map changes
its inverse by that correction, with the sign shown below, through degree `q`.
The two inverses solve the displayed equations over the same coefficient ring.
-/
public theorem inverse_correction_leading (I : Ideal R)
    (H Q : ι → List (R × List ι)) (hH : ∀ i, HasNoLowTerms (H i))
    (q : ℕ) (hq : 2 ≤ q)
    (hQ : ∀ i t, t ∈ Q i → q ≤ t.2.length)
    (x y s : ι → R) (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I)
    (heqx : ∀ i, x i + polynomialValue (H i) x = s i)
    (heqy : ∀ i, y i + polynomialValue (H i ++ Q i) y = s i) :
    ∀ i, x i - y i - polynomialValue (Q i) x ∈ I ^ (q + 1) := by
  have hxy := polynomial_high_order_inverse_stable I H Q hH q (by omega)
    hQ x y s hx hy heqx heqy
  intro i
  have hHdiff := polynomialValue_sub_mem_succ I (H i) (hH i)
    x y hx hy q (by omega) hxy
  have hQdiff : polynomialValue (Q i) x - polynomialValue (Q i) y ∈
      I ^ (q + 1) :=
    Ideal.pow_le_pow_right (by omega : q + 1 ≤ q + q - 1)
      (polynomialValue_sub_mem_order I (Q i) q (hQ i)
        x y hx hy q (by omega) hxy)
  have hsum := (I ^ (q + 1)).neg_mem ((I ^ (q + 1)).add_mem hHdiff hQdiff)
  have hix : x i = s i - polynomialValue (H i) x :=
    eq_sub_iff_add_eq.mpr (heqx i)
  have hiy : y i = s i - polynomialValue (H i ++ Q i) y :=
    eq_sub_iff_add_eq.mpr (heqy i)
  have hid : x i - y i - polynomialValue (Q i) x =
      -((polynomialValue (H i) x - polynomialValue (H i) y) +
        (polynomialValue (Q i) x - polynomialValue (Q i) y)) := by
    rw [hix, hiy, polynomialValue_append]
    ring
  rw [hid]
  exact hsum

/-- Principal-part correction law in a common frame.

The old discrepancy is `y - x`. The correcting coboundary in that frame is
`Q(x) - P(x)`. Replacing the old systems by `y - Q(y)` and `x - P(x)`
therefore changes the degree-`q` discrepancy to their difference. The proof
establishes, rather than assumes, that changing the argument of `Q` is of
order at least `q + 1`.
-/
public theorem finite_jet_correction_law (I : Ideal R)
    (P Q : ι → List (R × List ι)) (q : ℕ) (hq : 2 ≤ q)
    (hQ : ∀ i t, t ∈ Q i → q ≤ t.2.length)
    (x y : ι → R) (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I)
    (hxy : ∀ i, y i - x i ∈ I ^ q) :
    ∀ i,
      ((y i - polynomialValue (Q i) y) -
        (x i - polynomialValue (P i) x)) -
      ((y i - x i) -
        (polynomialValue (Q i) x - polynomialValue (P i) x)) ∈
        I ^ (q + 1) := by
  intro i
  have hdiff : polynomialValue (Q i) y - polynomialValue (Q i) x ∈
      I ^ (q + 1) :=
    Ideal.pow_le_pow_right (by omega : q + 1 ≤ q + q - 1)
      (polynomialValue_sub_mem_order I (Q i) q (hQ i)
        y x hy hx q (by omega) hxy)
  have hid :
      ((y i - polynomialValue (Q i) y) -
        (x i - polynomialValue (P i) x)) -
      ((y i - x i) -
        (polynomialValue (Q i) x - polynomialValue (P i) x)) =
      -(polynomialValue (Q i) y - polynomialValue (Q i) x) := by ring
  rw [hid]
  exact (I ^ (q + 1)).neg_mem hdiff

/-- A primitive that cancels the degree-`q` discrepancy raises the overlap
agreement from order `q` to order `q + 1`.
-/
public theorem finite_jet_correction_cancels (I : Ideal R)
    (P Q : ι → List (R × List ι)) (q : ℕ) (hq : 2 ≤ q)
    (hQ : ∀ i t, t ∈ Q i → q ≤ t.2.length)
    (x y : ι → R) (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I)
    (hxy : ∀ i, y i - x i ∈ I ^ q)
    (hcancel : ∀ i, (y i - x i) -
      (polynomialValue (Q i) x - polynomialValue (P i) x) ∈ I ^ (q + 1)) :
    ∀ i, (y i - polynomialValue (Q i) y) -
      (x i - polynomialValue (P i) x) ∈ I ^ (q + 1) := by
  intro i
  have h := (I ^ (q + 1)).add_mem
    (finite_jet_correction_law I P Q q hq hQ x y hx hy hxy i) (hcancel i)
  simpa only [sub_add_cancel] using h

end Theorem38

/- Component: FlatJetAlignment.lean -/

/-!
# Algebraic alignment by equivariant polynomial corrections

The statements here concern finite polynomial evaluations over an arbitrary
commutative ring, so the coefficients can be ambient germs. A matrix describes
the change of frame. An explicit polynomial equivariance identity is required
and is used to prove that subtracting the polynomial preserves a prescribed
finite overlap jet. A separate estimate proves that the same subtraction
removes a specified leading difference between two systems.

For Theorem 3.8 the relevant polynomials are obtained from flat global
sections. Their existence, local constancy on a compact reduced complex
space, and identification with geometric leading differences are not proved
by this module. In particular the hypotheses below are not a replacement
definition of the infinite-type hypothesis.
-/

namespace Theorem38

variable {R : Type*} [CommRing R] {ι : Type*}

private theorem mulVec_mem_ideal [Fintype ι]
    (I : Ideal R) (T : Matrix ι ι R) (y : ι → R)
    (hy : ∀ i, y i ∈ I) :
    ∀ i, T.mulVec y i ∈ I := by
  intro i
  rw [Matrix.mulVec_apply_eq_sum]
  exact I.sum_mem (fun j _ => I.mul_mem_left (T i j) (hy j))

/-- An equivariant polynomial of degree at least `d` changes an order-`k`
overlap discrepancy only in order `k + d - 1`.
-/
public theorem equivariant_correction_discrepancy [Fintype ι]
    (I : Ideal R) (T : Matrix ι ι R)
    (P Q : ι → List (R × List ι))
    (d : ℕ) (hP : ∀ i t, t ∈ P i → d ≤ t.2.length)
    (hequiv : ∀ z : ι → R, ∀ i,
      polynomialValue (P i) (T.mulVec z) =
        T.mulVec (fun j => polynomialValue (Q j) z) i)
    (x y : ι → R) (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I)
    (k : ℕ) (hk : 1 ≤ k)
    (hxy : ∀ i, x i - T.mulVec y i ∈ I ^ k) :
    ∀ i,
      ((x i - polynomialValue (P i) x) -
        T.mulVec (fun j => y j - polynomialValue (Q j) y) i) -
      (x i - T.mulVec y i) ∈ I ^ (k + d - 1) := by
  intro i
  have hdiff := polynomialValue_sub_mem_order I (P i) d (hP i)
    x (T.mulVec y) hx (mulVec_mem_ideal I T y hy) k hk hxy
  have hmul :
      T.mulVec (fun j => y j - polynomialValue (Q j) y) i =
      T.mulVec y i - T.mulVec (fun j => polynomialValue (Q j) y) i := by
    exact congrFun (Matrix.mulVec_sub T y
      (fun j => polynomialValue (Q j) y)) i
  have hid :
      ((x i - polynomialValue (P i) x) -
        T.mulVec (fun j => y j - polynomialValue (Q j) y) i) -
      (x i - T.mulVec y i) =
      -(polynomialValue (P i) x - polynomialValue (P i) (T.mulVec y)) := by
    rw [hmul, hequiv y i]
    ring
  rw [hid]
  exact (I ^ (k + d - 1)).neg_mem hdiff

/-- Subtracting equivariant polynomials of positive degree preserves every
finite jet to which the two original systems already agree.
-/
public theorem equivariant_correction_preserves_jet [Fintype ι]
    (I : Ideal R) (T : Matrix ι ι R)
    (P Q : ι → List (R × List ι))
    (d : ℕ) (hd : 1 ≤ d)
    (hP : ∀ i t, t ∈ P i → d ≤ t.2.length)
    (hequiv : ∀ z : ι → R, ∀ i,
      polynomialValue (P i) (T.mulVec z) =
        T.mulVec (fun j => polynomialValue (Q j) z) i)
    (x y : ι → R) (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I)
    (k : ℕ) (hk : 1 ≤ k)
    (hxy : ∀ i, x i - T.mulVec y i ∈ I ^ k) :
    ∀ i, (x i - polynomialValue (P i) x) -
      T.mulVec (fun j => y j - polynomialValue (Q j) y) i ∈ I ^ k := by
  intro i
  have hdiff := equivariant_correction_discrepancy I T P Q d hP
    hequiv x y hx hy k hk hxy i
  have hmem := Ideal.pow_le_pow_right (by omega : k ≤ k + d - 1) hdiff
  have hsum := (I ^ k).add_mem hmem (hxy i)
  simpa only [sub_add_cancel] using hsum

/-- If the leading difference from the target is a degree-`d` polynomial,
subtracting that polynomial at the current system aligns the next finite jet.
The change of argument from the target to the current system is proved to
have strictly higher order.
-/
public theorem polynomial_correction_aligns_jet
    (I : Ideal R) (P : ι → List (R × List ι))
    (d : ℕ) (hd : 2 ≤ d)
    (hP : ∀ i t, t ∈ P i → d ≤ t.2.length)
    (x v : ι → R) (hx : ∀ i, x i ∈ I) (hv : ∀ i, v i ∈ I)
    (hxv : ∀ i, x i - v i ∈ I ^ d)
    (hlead : ∀ i, x i - v i - polynomialValue (P i) v ∈ I ^ (d + 1)) :
    ∀ i, (x i - polynomialValue (P i) x) - v i ∈ I ^ (d + 1) := by
  intro i
  have hdiff : polynomialValue (P i) x - polynomialValue (P i) v ∈
      I ^ (d + 1) :=
    Ideal.pow_le_pow_right (by omega : d + 1 ≤ d + d - 1)
      (polynomialValue_sub_mem_order I (P i) d (hP i)
        x v hx hv d (by omega) hxv)
  have hid : (x i - polynomialValue (P i) x) - v i =
      (x i - v i - polynomialValue (P i) v) -
      (polynomialValue (P i) x - polynomialValue (P i) v) := by ring
  rw [hid]
  exact (I ^ (d + 1)).sub_mem (hlead i) hdiff

end Theorem38

/- Component: IdealGeneratorChange.lean -/

/-!
# Ideal generators under a change of variables tangent to the identity

This is the commutative-algebra part of Section 8.2 of the Theorem 3.8 handoff.
A finite invertible matrix changes generators without changing their ideal.
A matrix with entries in the maximal ideal of a local ring is a small
perturbation of zero in the algebraic sense: adding the identity gives a unit.
If the entries of the perturbation lie in the generated ideal, the generators
agree modulo its square.

The ring may later be a ring of holomorphic germs, but this module does not
construct the convergent holomorphic factorization or its neighborhood of
invertibility. Those are separate analytic obligations.
-/

namespace Theorem38

open Matrix

variable {R ι κ : Type*} [CommRing R]

/-- Finite linear combinations cannot enlarge the ideal of generators. -/
public theorem span_mulVec_le [Fintype κ]
    (A : Matrix ι κ R) (u : κ → R) :
    Ideal.span (Set.range (A *ᵥ u)) ≤ Ideal.span (Set.range u) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  rw [Matrix.mulVec_apply_eq_sum]
  exact (Ideal.span (Set.range u)).sum_mem fun j _ =>
    (Ideal.span (Set.range u)).mul_mem_left (A i j)
      (Ideal.subset_span (Set.mem_range_self j))

/-- A left inverse for a finite matrix suffices to preserve the generated ideal.
This formulation also allows rectangular matrices. -/
public theorem span_mulVec_eq_of_left_inverse [Fintype ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι κ R) (B : Matrix κ ι R)
    (hBA : B * A = 1) (u : κ → R) :
    Ideal.span (Set.range (A *ᵥ u)) = Ideal.span (Set.range u) := by
  apply le_antisymm (span_mulVec_le A u)
  have h := span_mulVec_le B (A *ᵥ u)
  simpa only [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec] using h

/-- In particular, a unit square matrix preserves the ideal of the input components. -/
public theorem span_mulVec_eq_of_isUnit [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (hA : IsUnit A) (u : ι → R) :
    Ideal.span (Set.range (A *ᵥ u)) = Ideal.span (Set.range u) := by
  rcases hA with ⟨a, rfl⟩
  exact span_mulVec_eq_of_left_inverse (a : Matrix ι ι R)
    (↑a⁻¹) (Units.inv_mul a) u

/-- A perturbation whose coefficients lie in `I` changes an `I`-valued
vector only by a vector in `I ^ 2`. -/
public theorem near_identity_sub_mem_square [Fintype ι] [DecidableEq ι]
    (I : Ideal R) (B : Matrix ι ι R) (u : ι → R)
    (hB : ∀ i j, B i j ∈ I) (hu : ∀ i, u i ∈ I) (i : ι) :
    ((1 + B) *ᵥ u) i - u i ∈ I ^ 2 := by
  have hsum : (B *ᵥ u) i ∈ I ^ 2 := by
    rw [Matrix.mulVec_apply_eq_sum, pow_two]
    exact (I * I).sum_mem fun j _ => Ideal.mul_mem_mul (hB i j) (hu j)
  simpa only [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply,
    add_sub_cancel_left] using hsum

/-- Over a commutative local ring, a matrix congruent to the identity modulo
the maximal ideal is invertible. The proof reduces its determinant to one in
the residue field. -/
public theorem isUnit_one_add_matrix_of_mem_maximalIdeal
    [IsLocalRing R] [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R)
    (hB : ∀ i j, B i j ∈ IsLocalRing.maximalIdeal R) :
    IsUnit (1 + B) := by
  have hBzero : (IsLocalRing.residue R).mapMatrix B = 0 := by
    ext i j
    exact (IsLocalRing.residue_eq_zero_iff _).mpr (hB i j)
  have hmap : (IsLocalRing.residue R).mapMatrix (1 + B) = 1 := by
    rw [map_add, map_one, hBzero, add_zero]
  apply (Matrix.isUnit_iff_isUnit_det (1 + B)).mpr
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  rw [(IsLocalRing.residue R).map_det, hmap, Matrix.det_one]
  exact one_ne_zero

/-- The algebraic generator conclusion needed for a local change of variables
with no linear correction. Properness says the original coordinates vanish
at the center; no invertible matrix is assumed separately. -/
public theorem local_near_identity_generators [IsLocalRing R]
    [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (u : ι → R)
    (hproper : Ideal.span (Set.range u) ≠ ⊤)
    (hB : ∀ i j, B i j ∈ Ideal.span (Set.range u)) :
    Ideal.span (Set.range ((1 + B) *ᵥ u)) = Ideal.span (Set.range u) ∧
      ∀ i, u i - ((1 + B) *ᵥ u) i ∈ (Ideal.span (Set.range u)) ^ 2 := by
  have hunit : IsUnit (1 + B) :=
    isUnit_one_add_matrix_of_mem_maximalIdeal B fun i j =>
      IsLocalRing.le_maximalIdeal hproper (hB i j)
  refine ⟨span_mulVec_eq_of_isUnit (1 + B) hunit u, ?_⟩
  intro i
  have h := near_identity_sub_mem_square (Ideal.span (Set.range u)) B u hB
    (fun j => Ideal.subset_span (Set.mem_range_self j)) i
  simpa only [neg_sub] using ((Ideal.span (Set.range u)) ^ 2).neg_mem h

end Theorem38

/- Component: FischerTensorBounds.lean -/

/-!
# Coefficient tensor estimates for the Fischer norm argument

The squared Hilbert norm of a finite complex coefficient array is the sum
of the squared absolute values of its entries.  We prove contraction and
permutation-averaging estimates directly for this array norm.  In the
contraction estimate, indices of slots that are not contracted remain
indices of the output.  There is no extra factor for an identity slot.

This file proves the finite tensor estimates only.  Identifying symmetric
coefficient arrays with homogeneous polynomials equipped with the weighted
Fischer norm, and connecting the tensor operations to homogeneous
polynomial composition, are separate obligations.
-/

namespace Theorem38

open scoped BigOperators

/-- The squared Hilbert norm of a finite complex coefficient array. -/
@[expose] public noncomputable def coefficientEnergy
    {ι : Type*} [Fintype ι] (a : ι → ℂ) : ℝ :=
  ∑ i, ‖a i‖ ^ 2

/-- Cauchy--Schwarz for contraction of two finite complex coefficient arrays.
No conjugation is required for this norm estimate. -/
public theorem complex_contraction_sq_le
    {ι : Type*} [Fintype ι] (a b : ι → ℂ) :
    ‖∑ i, a i * b i‖ ^ 2 ≤
      (∑ i, ‖a i‖ ^ 2) * (∑ i, ‖b i‖ ^ 2) := by
  have htriangle : ‖∑ i, a i * b i‖ ≤ ∑ i, ‖a i‖ * ‖b i‖ := by
    simpa only [norm_mul] using
      (norm_sum_le (Finset.univ : Finset ι) (fun i => a i * b i))
  calc
    ‖∑ i, a i * b i‖ ^ 2 ≤ (∑ i, ‖a i‖ * ‖b i‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 htriangle
    _ ≤ (∑ i, ‖a i‖ ^ 2) * (∑ i, ‖b i‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖) (fun i => ‖b i‖)

/-- Hilbert--Schmidt contraction with both sets of uncontracted indices retained.
The types `ι` and `η` can themselves index several tensor slots. -/
public theorem tensor_contraction_energy_le
    {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]
    (a : ι → κ → ℂ) (b : κ → η → ℂ) :
    (∑ i, ∑ l, ‖∑ k, a i k * b k l‖ ^ 2) ≤
      (∑ i, ∑ k, ‖a i k‖ ^ 2) * (∑ k, ∑ l, ‖b k l‖ ^ 2) := by
  calc
    (∑ i, ∑ l, ‖∑ k, a i k * b k l‖ ^ 2) ≤
        ∑ i, ∑ l, (∑ k, ‖a i k‖ ^ 2) * (∑ k, ‖b k l‖ ^ 2) :=
      Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun l _ =>
          complex_contraction_sq_le (a i) (fun k => b k l)
    _ = (∑ i, ∑ k, ‖a i k‖ ^ 2) * (∑ l, ∑ k, ‖b k l‖ ^ 2) := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
    _ = (∑ i, ∑ k, ‖a i k‖ ^ 2) * (∑ k, ∑ l, ‖b k l‖ ^ 2) := by
      rw [Finset.sum_comm (f := fun l k => ‖b k l‖ ^ 2)]

/-- The norm version of the contraction estimate. -/
public theorem tensor_contraction_norm_le
    {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]
    (a : ι → κ → ℂ) (b : κ → η → ℂ) :
    Real.sqrt (∑ i, ∑ l, ‖∑ k, a i k * b k l‖ ^ 2) ≤
      Real.sqrt (∑ i, ∑ k, ‖a i k‖ ^ 2) *
        Real.sqrt (∑ k, ∑ l, ‖b k l‖ ^ 2) := by
  calc
    Real.sqrt (∑ i, ∑ l, ‖∑ k, a i k * b k l‖ ^ 2) ≤
        Real.sqrt ((∑ i, ∑ k, ‖a i k‖ ^ 2) * (∑ k, ∑ l, ‖b k l‖ ^ 2)) :=
      Real.sqrt_le_sqrt (tensor_contraction_energy_le a b)
    _ = Real.sqrt (∑ i, ∑ k, ‖a i k‖ ^ 2) *
        Real.sqrt (∑ k, ∑ l, ‖b k l‖ ^ 2) :=
      Real.sqrt_mul (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _) _

/-- Multilinear evaluation of an ordered coefficient tensor.  Each slot can
be evaluated on a different vector, with no factor depending on dimension. -/
public theorem tensor_multilinear_evaluation_energy_le
    {α ι κ : Type*} [Fintype α] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (a : α → (κ → ι) → ℂ) (x : κ → ι → ℂ) :
    (∑ o, ‖∑ v : κ → ι, a o v * ∏ k, x k (v k)‖ ^ 2) ≤
      (∑ o, ∑ v : κ → ι, ‖a o v‖ ^ 2) * ∏ k, ∑ i, ‖x k i‖ ^ 2 := by
  have hpure :
      (∑ v : κ → ι, ‖∏ k, x k (v k)‖ ^ 2) = ∏ k, ∑ i, ‖x k i‖ ^ 2 := by
    simp_rw [norm_prod, ← Finset.prod_pow]
    exact (Fintype.prod_sum (fun k i => ‖x k i‖ ^ 2)).symm
  calc
    (∑ o, ‖∑ v : κ → ι, a o v * ∏ k, x k (v k)‖ ^ 2) ≤
        ∑ o, (∑ v : κ → ι, ‖a o v‖ ^ 2) *
          (∑ v : κ → ι, ‖∏ k, x k (v k)‖ ^ 2) :=
      Finset.sum_le_sum fun o _ => complex_contraction_sq_le (a o) (fun v => ∏ k, x k (v k))
    _ = (∑ o, ∑ v : κ → ι, ‖a o v‖ ^ 2) * ∏ k, ∑ i, ‖x k i‖ ^ 2 := by
      rw [hpure, Finset.sum_mul]

/-- Evaluation of an ordered coefficient tensor on repeated copies of a vector.
After identification with symmetric polynomial coefficients, this is the
squared Fischer evaluation estimate.  The tensor estimate itself does not
require that the input slots have already been symmetrized. -/
public theorem tensor_evaluation_energy_le
    {α ι : Type*} [Fintype α] [Fintype ι] (q : ℕ)
    (a : α → (Fin q → ι) → ℂ) (x : ι → ℂ) :
    (∑ o, ‖∑ v : Fin q → ι, a o v * ∏ k, x (v k)‖ ^ 2) ≤
      (∑ o, ∑ v : Fin q → ι, ‖a o v‖ ^ 2) * (∑ i, ‖x i‖ ^ 2) ^ q := by
  simpa using tensor_multilinear_evaluation_energy_le a (fun _ => x)

/-- Reindexing a coefficient array by a bijection preserves its Hilbert norm. -/
public theorem coefficient_energy_permute
    {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (a : κ → ℂ) :
    coefficientEnergy (fun i => a (e i)) = coefficientEnergy a := by
  exact e.sum_comp (fun i => ‖a i‖ ^ 2)

private theorem norm_sum_sq_le_card_mul_sum
    {ι : Type*} [Fintype ι] (a : ι → ℂ) :
    ‖∑ i, a i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, ‖a i‖ ^ 2 := by
  have htriangle := norm_sum_le (Finset.univ : Finset ι) a
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun _ => (1 : ℝ)) (fun i => ‖a i‖)
  calc
    ‖∑ i, a i‖ ^ 2 ≤ (∑ i, ‖a i‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2 htriangle
    _ ≤ (Fintype.card ι : ℝ) * ∑ i, ‖a i‖ ^ 2 := by simpa using hcs

/-- The mean of finitely many permutations does not increase coefficient energy.
This applies to symmetrizing the input slots of a coefficient tensor. -/
public theorem coefficient_energy_average_le
    {ι G : Type*} [Fintype ι] [Fintype G] [Nonempty G]
    (e : G → ι ≃ ι) (a : ι → ℂ) :
    coefficientEnergy (fun i => (Fintype.card G : ℝ)⁻¹ • ∑ g, a (e g i)) ≤
      coefficientEnergy a := by
  let c : ℝ := Fintype.card G
  have hc : 0 < c := by
    dsimp [c]
    exact_mod_cast (Fintype.card_pos (α := G))
  have hpoint (i : ι) :
      ‖c⁻¹ • ∑ g, a (e g i)‖ ^ 2 ≤ c⁻¹ ^ 2 * (c * ∑ g, ‖a (e g i)‖ ^ 2) := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hc.le), mul_pow]
    exact mul_le_mul_of_nonneg_left (norm_sum_sq_le_card_mul_sum (fun g => a (e g i)))
      (sq_nonneg _)
  change (∑ i, ‖c⁻¹ • ∑ g, a (e g i)‖ ^ 2) ≤ coefficientEnergy a
  calc
    (∑ i, ‖c⁻¹ • ∑ g, a (e g i)‖ ^ 2) ≤
        ∑ i, c⁻¹ ^ 2 * (c * ∑ g, ‖a (e g i)‖ ^ 2) :=
      Finset.sum_le_sum fun i _ => hpoint i
    _ = c⁻¹ ^ 2 * (c * ∑ g, ∑ i, ‖a (e g i)‖ ^ 2) := by
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = c⁻¹ ^ 2 * (c * (c * coefficientEnergy a)) := by
      have he (g : G) : (∑ i, ‖a (e g i)‖ ^ 2) = coefficientEnergy a :=
        coefficient_energy_permute (e g) a
      simp_rw [he]
      simp [c]
    _ = coefficientEnergy a := by field_simp [ne_of_gt hc]

/-- Average over all permutations of the input slots of a coefficient tensor.
The output index is retained unchanged. -/
@[expose] public noncomputable def symmetricCoefficientTensor
    {α ι : Type*} (q : ℕ)
    (a : α × (Fin q → ι) → ℂ) (p : α × (Fin q → ι)) : ℂ :=
  (Fintype.card (Equiv.Perm (Fin q)) : ℝ)⁻¹ •
    ∑ σ : Equiv.Perm (Fin q), a (p.1, p.2 ∘ σ)

/-- Input-slot symmetrization does not increase the squared Hilbert norm. -/
public theorem tensor_symmetrization_energy_le
    {α ι : Type*} [Fintype α] [Fintype ι] (q : ℕ)
    (a : α × (Fin q → ι) → ℂ) :
    coefficientEnergy (symmetricCoefficientTensor q a) ≤ coefficientEnergy a := by
  let e : Equiv.Perm (Fin q) →
      (α × (Fin q → ι)) ≃ (α × (Fin q → ι)) := fun σ =>
    Equiv.prodCongr (Equiv.refl α) (Equiv.arrowCongr σ.symm (Equiv.refl ι))
  exact coefficient_energy_average_le e a

end Theorem38

/- Component: CechOverlapBounds.lean -/

/-!
# Pointwise overlap bounds and bounded extension of a primitive

These are the norm and finite-cover calculations from Section 4 of
`Theorem_3_8_Lean_Handoff.md`. The overlap theorem does not require an
unbounded real supremum. It proves the estimate separately at every point.

This module is a general core, not the geometric linearization theorem.
Constructing its cochains and isometric transports from the geometric
data, and proving that the discrepancy is a coboundary, are separate tasks.
-/

namespace Theorem38

/-- The factor two in the passage from small overlaps to full overlaps.
Distinct singular charts are disjoint, while a singular small chart equals
its full central chart. The cocycle relation is used only for the whole `g`. -/
public theorem recoverOverlapBound
    {J P E : Type*} [SeminormedAddCommGroup E]
    (U Ustar : J → Set P) (regular : J → Prop)
    (g : J → J → P → E) (transport : J → J → P → E → E)
    (C : ℝ) (hC : 0 ≤ C)
    (hsmall_subset : ∀ j, Ustar j ⊆ U j)
    (hcover : ∀ j p, p ∈ U j → ∃ k, p ∈ Ustar k)
    (hsing_star : ∀ j, ¬ regular j → Ustar j = U j)
    (hsing_disjoint : ∀ j k, ¬ regular j → ¬ regular k → j ≠ k →
      Disjoint (U j) (U k))
    (hdiag : ∀ j p, p ∈ U j → g j j p = 0)
    (hreverse : ∀ j k p, p ∈ U j → p ∈ U k → ‖g j k p‖ = ‖g k j p‖)
    (htransport : ∀ j k p v, p ∈ U j → p ∈ U k →
      ‖transport j k p v‖ = ‖v‖)
    (hcocycle : ∀ j k l p, p ∈ U j → p ∈ U k → p ∈ U l →
      g j k p = g j l p - transport j k p (g k l p))
    (hsmall : ∀ j k p, regular j → p ∈ U j → p ∈ Ustar k → ‖g j k p‖ ≤ C)
    (a b : J) (p : P) (hpa : p ∈ U a) (hpb : p ∈ U b) :
    ‖g a b p‖ ≤ 2 * C := by
  classical
  by_cases ha : regular a
  · by_cases hb : regular b
    · obtain ⟨l, hpl⟩ := hcover a p hpa
      calc
        ‖g a b p‖ = ‖g a l p - transport a b p (g b l p)‖ := by
          rw [hcocycle a b l p hpa hpb (hsmall_subset l hpl)]
        _ ≤ ‖g a l p‖ + ‖transport a b p (g b l p)‖ := norm_sub_le _ _
        _ = ‖g a l p‖ + ‖g b l p‖ := by
          rw [htransport a b p (g b l p) hpa hpb]
        _ ≤ C + C := add_le_add (hsmall a l p ha hpa hpl) (hsmall b l p hb hpb hpl)
        _ = 2 * C := by ring
    · have hps : p ∈ Ustar b := by rw [hsing_star b hb]; exact hpb
      exact (hsmall a b p ha hpa hps).trans (by linarith only [hC])
  · by_cases hb : regular b
    · have hps : p ∈ Ustar a := by rw [hsing_star a ha]; exact hpa
      rw [hreverse a b p hpa hpb]
      exact (hsmall b a p hb hpb hps).trans (by linarith only [hC])
    · by_cases hab : a = b
      · subst b
        rw [hdiag a p hpa, norm_zero]
        exact mul_nonneg (by norm_num) hC
      · exact False.elim ((Set.disjoint_left.mp (hsing_disjoint a b ha hb hab)) hpa hpb)

/-- Extend the same chosen primitive, retaining the factor `2 * K * D`.
Here the normed spaces can be spaces of already bounded cochains; no real
`sSup` of an unbounded family is used. -/
public theorem boundedAmbientPrimitive
    {A F G : Type*} [SeminormedAddCommGroup A] [SeminormedAddCommGroup F]
    [SeminormedAddCommGroup G]
    (delta : A → G) (restrict : F → A) (g : G) (K D C : ℝ)
    (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hsolve : ∃ a : A, delta a = g ∧ ‖a‖ ≤ K * ‖g‖)
    (hextend : ∀ a : A, ∃ f : F, restrict f = a ∧ ‖f‖ ≤ D * ‖a‖)
    (hrecover : ‖g‖ ≤ 2 * C) :
    ∃ f : F, delta (restrict f) = g ∧ ‖f‖ ≤ (2 * K * D) * C := by
  obtain ⟨a, ha, hna⟩ := hsolve
  obtain ⟨f, hf, hnf⟩ := hextend a
  refine ⟨f, ?_, ?_⟩
  · rw [hf]
    exact ha
  · calc
      ‖f‖ ≤ D * ‖a‖ := hnf
      _ ≤ D * (K * ‖g‖) := mul_le_mul_of_nonneg_left hna hD
      _ ≤ D * (K * (2 * C)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrecover hK) hD
      _ = (2 * K * D) * C := by ring

/-- The final scalar inequality in the correction step. -/
public theorem correctionCostBound (cost divisor majorant discrepancy correction : ℝ)
    (hcost : 0 ≤ cost) (hdivisor : 0 < divisor) (hmajorant : 0 ≤ majorant)
    (hcap : cost ≤ divisor⁻¹)
    (hdiscrepancy : discrepancy ≤ divisor * majorant)
    (hcorrection : correction ≤ cost * discrepancy) : correction ≤ majorant := by
  calc
    correction ≤ cost * discrepancy := hcorrection
    _ ≤ cost * (divisor * majorant) :=
      mul_le_mul_of_nonneg_left hdiscrepancy hcost
    _ ≤ divisor⁻¹ * (divisor * majorant) :=
      mul_le_mul_of_nonneg_right hcap (mul_nonneg hdivisor.le hmajorant)
    _ = majorant := by rw [← mul_assoc, inv_mul_cancel₀ hdivisor.ne', one_mul]

end Theorem38

/- Component: CoherentCorrections.lean -/

/-!
# One coherent sequence from an extension operation

This is the recursion part of Section 7 of `Theorem_3_8_Lean_Handoff.md`.
The analytic and geometric construction of an extension of each valid state
is not proved here. In particular this theorem cannot be used to replace
the required obstruction-vanishing and coefficient-bound proofs.
-/

universe u v

namespace Theorem38

/-- Choose the next state from the previous state, never independently from
scratch. Each state may contain all coefficients and invariants up to its
degree. -/
@[expose] public noncomputable def correctionStates
    (State : Nat → Type u) (initial : State 0)
    (Step : (n : Nat) → State n → State (n + 1) → Prop)
    (extend : ∀ n s, ∃ t, Step n s t) : (n : Nat) → State n
  | 0 => initial
  | n + 1 => Classical.choose (extend n (correctionStates State initial Step extend n))

public theorem correctionStates_zero
    (State : Nat → Type u) (initial : State 0)
    (Step : (n : Nat) → State n → State (n + 1) → Prop)
    (extend : ∀ n s, ∃ t, Step n s t) :
    correctionStates State initial Step extend 0 = initial := rfl

/-- Every successor of the same state sequence is an allowed extension. -/
public theorem correctionStates_step
    (State : Nat → Type u) (initial : State 0)
    (Step : (n : Nat) → State n → State (n + 1) → Prop)
    (extend : ∀ n s, ∃ t, Step n s t) (n : Nat) :
    Step n (correctionStates State initial Step extend n)
      (correctionStates State initial Step extend (n + 1)) :=
  Classical.choose_spec (extend n (correctionStates State initial Step extend n))

/-- Reading a previously chosen coefficient in a later state gives exactly
the same coefficient. The preservation requirement is imposed on each
successor, not on independent finite-stage existence witnesses. -/
public theorem correctionStates_prefix
    (State : Nat → Type u) (initial : State 0)
    (Step : (n : Nat) → State n → State (n + 1) → Prop)
    (extend : ∀ n s, ∃ t, Step n s t)
    {Coefficient : Type v} (read : ∀ n, State n → Nat → Coefficient)
    (preserve : ∀ n s t, Step n s t → ∀ q, q ≤ n → read (n + 1) t q = read n s q)
    (q n : Nat) (hqn : q ≤ n) :
    read n (correctionStates State initial Step extend n) q =
      read q (correctionStates State initial Step extend q) q := by
  induction hqn with
  | refl => rfl
  | @step n hqn ih =>
    exact (preserve n _ _ (correctionStates_step State initial Step extend n) q hqn).trans ih

/-- The single coefficient sequence is recovered from the compatible
states, with every finite prefix agreeing with that sequence. -/
public theorem exists_coherent_corrections
    (State : Nat → Type u) (initial : State 0)
    (Step : (n : Nat) → State n → State (n + 1) → Prop)
    (extend : ∀ n s, ∃ t, Step n s t)
    {Coefficient : Type v} (read : ∀ n, State n → Nat → Coefficient)
    (preserve : ∀ n s t, Step n s t → ∀ q, q ≤ n → read (n + 1) t q = read n s q) :
    ∃ states : (n : Nat) → State n, ∃ coefficients : Nat → Coefficient,
      states 0 = initial ∧ (∀ n, Step n (states n) (states (n + 1))) ∧
      (∀ n q, q ≤ n → read n (states n) q = coefficients q) := by
  refine ⟨correctionStates State initial Step extend,
    fun q => read q (correctionStates State initial Step extend q) q, rfl, ?_, ?_⟩
  · exact correctionStates_step State initial Step extend
  · intro n q hqn
    exact correctionStates_prefix State initial Step extend read preserve q n hqn

end Theorem38

/- Component: Theorem38Neighborhoods.lean -/

/-!
# Finite shrinking for the final gluing step of Theorem 3.8

These are purely topological lemmas. They do not assert the existence of the
analytic linearization or supply the missing geometric-to-analytic bridges.
The pairwise regions may be empty, in which case the resulting neighborhoods
are disjoint. The original finite index set is preserved.
-/

public section

open Set Filter
open scoped Topology

namespace SiegelMajorant.Theorem38

/-- Compact sets whose intersection lies in an open set have open neighborhoods
whose intersection lies in that open set. No normality of the ambient space is
assumed. -/
theorem open_pair_shrink {X : Type*} [TopologicalSpace X] [T2Space X]
    {L K W : Set X} (hL : IsCompact L) (hK : IsCompact K)
    (hW : IsOpen W) (hLK : L ∩ K ⊆ W) :
    ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ L ⊆ A ∧ K ⊆ B ∧ A ∩ B ⊆ W := by
  have hdisj : Disjoint (L \ W) (K \ W) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hx.2 (hLK ⟨hx.1, hy.1⟩)
  obtain ⟨A, B, hAo, hBo, hLA, hKB, hAB⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hL.diff hW) (hK.diff hW) hdisj
  refine ⟨A ∪ W, B ∪ W, hAo.union hW, hBo.union hW, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxW : x ∈ W
    · exact Or.inr hxW
    · exact Or.inl (hLA ⟨hx, hxW⟩)
  · intro x hx
    by_cases hxW : x ∈ W
    · exact Or.inr hxW
    · exact Or.inl (hKB ⟨hx, hxW⟩)
  · intro x hx
    rcases hx.1 with hxa | hxw
    · rcases hx.2 with hxb | hxw
      · exact False.elim (Set.disjoint_left.mp hAB hxa hxb)
      · exact hxw
    · exact hxw

/-- Simultaneously shrink a finite family of neighborhoods so that every new
pairwise intersection lies in its prescribed open region. -/
theorem finite_neighborhood_shrink {X J : Type*}
    [TopologicalSpace X] [T2Space X] [Finite J]
    (L U : J → Set X) (W : J → J → Set X)
    (hL : ∀ i, IsCompact (L i)) (hU : ∀ i, IsOpen (U i))
    (hLU : ∀ i, L i ⊆ U i) (hW : ∀ i j, IsOpen (W i j))
    (hLW : ∀ i j, L i ∩ L j ⊆ W i j) :
    ∃ V : J → Set X, (∀ i, IsOpen (V i)) ∧
      (∀ i, L i ⊆ V i) ∧ (∀ i, V i ⊆ U i) ∧
      (∀ i j, V i ∩ V j ⊆ W i j) := by
  classical
  choose A B hA hB hLA hLB hAB using
    (fun i j => open_pair_shrink (hL i) (hL j) (hW i j) (hLW i j))
  let V : J → Set X := fun i => U i ∩ (⋂ j, A i j) ∩ (⋂ j, B j i)
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ((hU i).inter (isOpen_iInter_of_finite (hA i))).inter
      (isOpen_iInter_of_finite (fun j => hB j i))
  · intro i x hx
    exact ⟨⟨hLU i hx, mem_iInter.mpr (fun j => hLA i j hx)⟩,
      mem_iInter.mpr (fun j => hLB j i hx)⟩
  · intro i x hx
    exact hx.1.1
  · intro i j x hx
    exact hAB i j ⟨mem_iInter.mp hx.1.1.2 j, mem_iInter.mp hx.2.2 i⟩

/-- The simultaneous shrinking preserves a cover of the center, with the same
finite index set. It does not require retaining every original center patch. -/
theorem finite_compact_cover_shrink {X J : Type*}
    [TopologicalSpace X] [T2Space X] [Finite J]
    (Z : Set X) (L U : J → Set X) (W : J → J → Set X)
    (hcover : Z ⊆ ⋃ i, L i)
    (hL : ∀ i, IsCompact (L i)) (hU : ∀ i, IsOpen (U i))
    (hLU : ∀ i, L i ⊆ U i) (hW : ∀ i j, IsOpen (W i j))
    (hLW : ∀ i j, L i ∩ L j ⊆ W i j) :
    ∃ V : J → Set X, (∀ i, IsOpen (V i)) ∧
      (∀ i, L i ⊆ V i) ∧ (∀ i, V i ⊆ U i) ∧
      (∀ i j, V i ∩ V j ⊆ W i j) ∧ Z ⊆ ⋃ i, V i := by
  obtain ⟨V, hVo, hLV, hVU, hVW⟩ :=
    finite_neighborhood_shrink L U W hL hU hLU hW hLW
  refine ⟨V, hVo, hLV, hVU, hVW, hcover.trans ?_⟩
  exact iUnion_mono hLV

end SiegelMajorant.Theorem38

/- Axiom audit of all exported component theorems and the reused Siegel theorem. -/
#print axioms Theorem38.scaled_divisor_lower
#print axioms Theorem38.scaled_divisor_subadditive
#print axioms Theorem38.weighted_sum_scale
#print axioms Theorem38.scalar_coeff_nonneg
#print axioms Theorem38.weighted_sum_mono
#print axioms Theorem38.scalar_coeff_dominates
#print axioms Theorem38.scalar_scaled_recurrence
#print axioms Theorem38.scalar_coeff_exp_bound
#print axioms Theorem38.scalar_coeff_summable
#print axioms Theorem38.scalar_majorant_exists
#print axioms Theorem38.exponential_derivative_small_radius
#print axioms Theorem38.scalar_derivative_small_radius
#print axioms Theorem38.finite_filtration_fixed_point
#print axioms Theorem38.polynomialValue_append
#print axioms Theorem38.wordValue_mem_pow
#print axioms Theorem38.wordValue_sub_mem_pow
#print axioms Theorem38.polynomialValue_mem_pow
#print axioms Theorem38.polynomialValue_mem_square
#print axioms Theorem38.polynomialValue_sub_mem_order
#print axioms Theorem38.polynomialValue_sub_mem_succ
#print axioms Theorem38.nilpotent_polynomial_inverse
#print axioms Theorem38.polynomial_inverse_first_order
#print axioms Theorem38.polynomial_inverse_stable
#print axioms Theorem38.polynomial_high_order_inverse_stable
#print axioms Theorem38.jetIdeal_pow
#print axioms Theorem38.quotient_polynomial_inverse
#print axioms Theorem38.approximate_inverse_unique
#print axioms Theorem38.exponentWord_length
#print axioms Theorem38.exponentWord_eval
#print axioms Theorem38.polynomialWords_eval
#print axioms Theorem38.polynomialWords_min_degree
#print axioms Theorem38.mvPolynomial_eval_mem_pow
#print axioms Theorem38.mvPolynomial_eval_sub_mem_order
#print axioms Theorem38.mvPolynomial_nilpotent_inverse
#print axioms Theorem38.mvPolynomial_approximate_inverse_unique
#print axioms Theorem38.polynomial_coefficient_lift_independence
#print axioms Theorem38.inverse_correction_leading
#print axioms Theorem38.finite_jet_correction_law
#print axioms Theorem38.finite_jet_correction_cancels
#print axioms Theorem38.equivariant_correction_discrepancy
#print axioms Theorem38.equivariant_correction_preserves_jet
#print axioms Theorem38.polynomial_correction_aligns_jet
#print axioms Theorem38.span_mulVec_le
#print axioms Theorem38.span_mulVec_eq_of_left_inverse
#print axioms Theorem38.span_mulVec_eq_of_isUnit
#print axioms Theorem38.near_identity_sub_mem_square
#print axioms Theorem38.isUnit_one_add_matrix_of_mem_maximalIdeal
#print axioms Theorem38.local_near_identity_generators
#print axioms Theorem38.complex_contraction_sq_le
#print axioms Theorem38.tensor_contraction_energy_le
#print axioms Theorem38.tensor_contraction_norm_le
#print axioms Theorem38.tensor_multilinear_evaluation_energy_le
#print axioms Theorem38.tensor_evaluation_energy_le
#print axioms Theorem38.coefficient_energy_permute
#print axioms Theorem38.coefficient_energy_average_le
#print axioms Theorem38.tensor_symmetrization_energy_le
#print axioms Theorem38.recoverOverlapBound
#print axioms Theorem38.boundedAmbientPrimitive
#print axioms Theorem38.correctionCostBound
#print axioms Theorem38.correctionStates_zero
#print axioms Theorem38.correctionStates_step
#print axioms Theorem38.correctionStates_prefix
#print axioms Theorem38.exists_coherent_corrections
#print axioms SiegelMajorant.Theorem38.open_pair_shrink
#print axioms SiegelMajorant.Theorem38.finite_neighborhood_shrink
#print axioms SiegelMajorant.Theorem38.finite_compact_cover_shrink
#print axioms SiegelMajorant.theorem_II_1_1
#print axioms SiegelMajorant.theorem_II_1_1_exists
