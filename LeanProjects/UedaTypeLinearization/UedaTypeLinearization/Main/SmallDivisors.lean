module

public import UedaTypeLinearization.MinimalStrategyCore

/-!
# Numerical inputs for the main theorems of MS01_EN_v0_2_10

Source status: authored and statically inspected on 2026-11-30; NOT compiled
in this session (the fixed Lean toolchain is unavailable).

This module supplies the numerical part of Corollaries 3.9 and 3.10.
It does not construct a curve, its Picard group, a covering, or a Cech
solution operator. Those mathematical tasks are not hidden in this record.
Indices `n` for K and D correspond to the manuscript degree nu = n + 2.
-/

namespace Ueda.Main

open scoped BigOperators

/-- Exactly the small-divisor hypotheses used by `Ueda.theorem38_relative`.
The inequalities concern positive indices only; the value of e at zero is
irrelevant. This is an intermediate numerical certificate, not a geometric
linearization hypothesis. -/
public structure SmallDivisorControl (K D : ℕ → ℝ) where
  e : ℕ → ℝ
  B : ℝ
  alpha : ℝ
  e_pos : ∀ n, 0 < n → 0 < e n
  B_pos : 0 < B
  alpha_pos : 0 < alpha
  polynomial : ∀ n, 0 < n → (e n)⁻¹ ≤ B * (n : ℝ) ^ alpha
  difference : ∀ p q, q < p → 0 < q → e (p - q) ≤ e p + e q
  cost : ∀ n, 2 * K n * D n ≤ (e (n + 1))⁻¹

/-- A positive uniform bound on the correction costs gives a constant
small-divisor sequence. No positivity of K or D is needed for this lemma. -/
@[expose] public noncomputable def SmallDivisorControl.ofBounded
    (K D : ℕ → ℝ) (A : ℝ) (hA : 0 < A)
    (hcost : ∀ n, 2 * K n * D n ≤ A) : SmallDivisorControl K D where
  e := fun _ => A⁻¹
  B := A
  alpha := 1
  e_pos := fun _ _ => inv_pos.mpr hA
  B_pos := hA
  alpha_pos := by norm_num
  polynomial := by
    intro n hn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hn)
    simpa only [inv_inv, Real.rpow_one, mul_one] using
      (mul_le_mul_of_nonneg_left hnR hA.le)
  difference := by
    intro p q hpq hq
    exact le_add_of_nonneg_right (inv_pos.mpr hA).le
  cost := by
    intro n
    simpa only [inv_inv] using hcost n

/-- An explicit positive bound for an arbitrary finite family of real costs.
This is the finite-family step useful for the rank-one torsion case. -/
public theorem finite_family_positive_bound {A : Type*} [Fintype A]
    (cost : A → ℝ) : ∃ B : ℝ, 0 < B ∧ ∀ a, cost a ≤ B := by
  classical
  let B : ℝ := 1 + ∑ a : A, |cost a|
  have hs : 0 ≤ ∑ a : A, |cost a| :=
    Finset.sum_nonneg (fun a _ => abs_nonneg (cost a))
  refine ⟨B, by dsimp [B]; linarith, ?_⟩
  intro a
  have ha : |cost a| ≤ ∑ b : A, |cost b| :=
    Finset.single_le_sum (fun b _ => abs_nonneg (cost b)) (Finset.mem_univ a)
  dsimp [B]
  linarith [le_abs_self (cost a)]

/-- Once degreewise costs have been bounded by finitely many models,
the required small-divisor sequence is constructed. Identifying those
models with powers of a torsion line bundle is a separate geometric step. -/
public theorem smallDivisorControl_of_finite_models
    {A : Type*} [Fintype A] (K D : ℕ → ℝ)
    (cost : A → ℝ) (index : ℕ → A)
    (hcost : ∀ n, 2 * K n * D n ≤ cost (index n)) :
    Nonempty (SmallDivisorControl K D) := by
  obtain ⟨B, hB, hb⟩ := finite_family_positive_bound cost
  exact ⟨SmallDivisorControl.ofBounded K D B hB
    (fun n => (hcost n).trans (hb (index n)))⟩

section InvariantMetric

variable {G : Type*} [CommGroup G] [MetricSpace G]

/-- The distance of a power to the identity. In the intended application,
G is the unitary-flat line-bundle group with the invariant flat metric. -/
@[expose] public def powerDistance (g : G) (n : ℕ) : ℝ := dist 1 (g ^ n)

/-- The difference inequality comes from translation invariance and the
triangle inequality, not from a separate assumption on the sequence. -/
public theorem powerDistance_difference
    (g : G)
    (hinvariant : ∀ a b c : G, dist (a * c) (b * c) = dist a b)
    (p q : ℕ) (hpq : q < p) :
    powerDistance g (p - q) ≤ powerDistance g p + powerDistance g q := by
  have hpow : g ^ (p - q) * g ^ q = g ^ p := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hpq)]
  have hdist := hinvariant 1 (g ^ (p - q)) (g ^ q)
  simp only [one_mul, hpow] at hdist
  dsimp [powerDistance]
  rw [← hdist]
  calc
    dist (g ^ q) (g ^ p) ≤ dist (g ^ q) 1 + dist 1 (g ^ p) :=
      dist_triangle _ _ _
    _ = dist 1 (g ^ p) + dist 1 (g ^ q) := by
      rw [dist_comm (g ^ q) 1, add_comm]

/-- A Diophantine lower bound is strictly positive at every positive index. -/
public theorem powerDistance_pos_of_diophantine
    (g : G) (c alpha : ℝ) (hc : 0 < c)
    (hlower : ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤ powerDistance g n)
    (n : ℕ) (hn : 0 < n) : 0 < powerDistance g n := by
  exact lt_of_lt_of_le
    (mul_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) (-alpha)))
    (hlower n hn)

/-- In particular, no positive power of a Diophantine element is trivial. -/
public theorem diophantine_power_ne_one
    (g : G) (c alpha : ℝ) (hc : 0 < c)
    (hlower : ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤ powerDistance g n)
    (n : ℕ) (hn : 0 < n) : g ^ n ≠ 1 := by
  intro h
  have hp := powerDistance_pos_of_diophantine g c alpha hc hlower n hn
  simpa [powerDistance, h] using hp

/-- Reciprocal estimate with the original real exponent and constants.
This is the arithmetic in e_mu = d(1,L^mu)/C, not an asymptotic replacement. -/
public theorem scaled_distance_reciprocal
    (g : G) (c alpha C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hlower : ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤ powerDistance g n)
    (n : ℕ) (hn : 0 < n) :
    (powerDistance g n / C)⁻¹ ≤ (C / c) * (n : ℝ) ^ alpha := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpower : 0 < (n : ℝ) ^ alpha := Real.rpow_pos_of_pos hnR alpha
  have hd := powerDistance_pos_of_diophantine g c alpha hc hlower n hn
  have hlow : c / (n : ℝ) ^ alpha ≤ powerDistance g n := by
    simpa only [Real.rpow_neg hnR.le, div_eq_mul_inv] using hlower n hn
  have hmul : c ≤ (n : ℝ) ^ alpha * powerDistance g n := by
    have h := (div_le_iff₀ hpower).mp hlow
    nlinarith
  rw [inv_div]
  apply (div_le_iff₀ hd).mpr
  calc
    C = (C / c) * c := by field_simp [ne_of_gt hc]
    _ ≤ (C / c) * ((n : ℝ) ^ alpha * powerDistance g n) :=
      mul_le_mul_of_nonneg_left hmul (div_nonneg hC.le hc.le)
    _ = (C / c) * (n : ℝ) ^ alpha * powerDistance g n := by ring

/-- Construct all Siegel hypotheses from the invariant metric and the
uniform Cech/extension bounds in Corollary 3.10. The only geometric
estimates supplied here are K_n <= K0/d and D_n <= D0. -/
@[expose] public noncomputable def SmallDivisorControl.ofDiophantine
    (K D : ℕ → ℝ) (hK : ∀ n, 0 ≤ K n) (hD : ∀ n, 0 ≤ D n)
    (g : G)
    (hinvariant : ∀ a b c : G, dist (a * c) (b * c) = dist a b)
    (c alpha K0 D0 : ℝ) (hc : 0 < c) (halpha : 0 < alpha)
    (hK0 : 0 < K0) (hD0 : 0 < D0)
    (hlower : ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤ powerDistance g n)
    (hKbound : ∀ n, K n ≤ K0 / powerDistance g (n + 1))
    (hDbound : ∀ n, D n ≤ D0) : SmallDivisorControl K D where
  e := fun n => powerDistance g n / (2 * D0 * K0)
  B := (2 * D0 * K0) / c
  alpha := alpha
  e_pos := by
    intro n hn
    exact div_pos (powerDistance_pos_of_diophantine g c alpha hc hlower n hn)
      (by positivity)
  B_pos := by positivity
  alpha_pos := halpha
  polynomial := by
    intro n hn
    exact scaled_distance_reciprocal g c alpha (2 * D0 * K0) hc
      (by positivity) hlower n hn
  difference := by
    intro p q hpq hq
    have h := div_le_div_of_nonneg_right
      (powerDistance_difference g hinvariant p q hpq)
      (show 0 ≤ 2 * D0 * K0 by positivity)
    simpa only [add_div] using h
  cost := by
    intro n
    have hd : 0 < powerDistance g (n + 1) :=
      powerDistance_pos_of_diophantine g c alpha hc hlower (n + 1) (by omega)
    have hprod : K n * D n ≤ (K0 / powerDistance g (n + 1)) * D0 :=
      mul_le_mul (hKbound n) (hDbound n) (hD n) (div_nonneg hK0.le hd.le)
    calc
      2 * K n * D n = 2 * (K n * D n) := by ring
      _ ≤ 2 * ((K0 / powerDistance g (n + 1)) * D0) :=
        mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ = (powerDistance g (n + 1) / (2 * D0 * K0))⁻¹ := by
        rw [inv_div]
        ring

end InvariantMetric

end Ueda.Main
