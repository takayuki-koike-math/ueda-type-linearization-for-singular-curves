module

public import SiegelMajorant.AppendixA2Products
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Numerical cases in the proof of Lemma II.1.4

Koike's lecture notes, version 1.2, Appendix §A.2, pp. 782–787.
We clear the positive power of 8 in the desired inequality. The case
k ≥ 2t − 2 uses the endpoint argument of the notes; the final floor-ratio
bound is proved directly rather than by comparing k with k + 2.
The list and indexed-product formulations are connected in a later file.
-/

namespace SiegelMajorant

private theorem a2_square_le (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ 2 ≤ b ^ 2 := by
  have hb : 0 ≤ b := le_trans ha hab
  have h := mul_nonneg (sub_nonneg.mpr hab) (add_nonneg hb ha)
  nlinarith only [h]

/-- Case 1, with the positive denominator `8^(t-1)` cleared. -/
public theorem a2_case1_scaled (k t : ℕ) (ht : 2 ≤ t)
    (hk : k < 2 * t - 2) (L : ℝ) (hL : 1 ≤ L) :
    (k : ℝ) ^ 3 ≤ (8 : ℝ) ^ (t - 1) * L := by
  have h := lemma_A_2_1 t ht
  have hkN : k ≤ 2 ^ (t - 1) := by
    rw [show t - 1 = (t - 2) + 1 by omega, pow_succ]
    omega
  have hkR : (k : ℝ) ≤ (2 : ℝ) ^ (t - 1) := by exact_mod_cast hkN
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hB : 0 ≤ (2 : ℝ) ^ (t - 1) := le_trans hk0 hkR
  have hsq := a2_square_le _ _ hk0 hkR
  have hpow : ((2 : ℝ) ^ (t - 1)) ^ 3 = (8 : ℝ) ^ (t - 1) := by
    calc
      ((2 : ℝ) ^ (t - 1)) ^ 3 = (2 : ℝ) ^ ((t - 1) * 3) := by rw [pow_mul]
      _ = (2 : ℝ) ^ (3 * (t - 1)) := by rw [Nat.mul_comm (t - 1) 3]
      _ = (8 : ℝ) ^ (t - 1) := by rw [pow_mul] <;> norm_num
  calc
    (k : ℝ) ^ 3 = (k : ℝ) * (k : ℝ) ^ 2 := by ring
    _ ≤ (2 : ℝ) ^ (t - 1) * (k : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hkR (sq_nonneg _)
    _ ≤ (2 : ℝ) ^ (t - 1) * ((2 : ℝ) ^ (t - 1)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hB
    _ = ((2 : ℝ) ^ (t - 1)) ^ 3 := by ring
    _ = (8 : ℝ) ^ (t - 1) := hpow
    _ = (8 : ℝ) ^ (t - 1) * 1 := by rw [mul_one]
    _ ≤ (8 : ℝ) ^ (t - 1) * L :=
      mul_le_mul_of_nonneg_left hL (pow_nonneg (by norm_num) _)

/-- Case 2: combine the two cubic endpoint estimates and A.2.4 (iv). -/
public theorem a2_case2_endpoint_bound (k g t η L : ℝ)
    (ht : 2 ≤ t) (hg : t - 1 ≤ g) (hkg : g ≤ k - g)
    (hlo : g + 1 ≤ η) (hhi : η ≤ k) (hcut : g + t - 1 ≤ k)
    (hLlow : η ≤ g + t - 1 → (k - η + 1) * (η - t + 1) ^ 2 ≤ L)
    (hLhigh : g + t - 1 ≤ η →
      (k - η + 1) * ((η - g - t + 2) * g) ^ 2 ≤ L) :
    (k - g) * (g - t + 2) ^ 2 ≤ L := by
  have hcomp := lemma_A_2_4_iv k g t ht hg hkg
  by_cases hη : η ≤ g + t - 1
  · have h := lemma_A_2_3 t k (g + 1) (g + t - 1) η
      (by linarith only [hg]) hlo hη hcut
    have h₁ : (k + 1 - (g + 1)) * ((g + 1) - (t - 1)) ^ 2 =
        (k - g) * (g - t + 2) ^ 2 := by ring
    have h₂ : (k + 1 - (g + t - 1)) * ((g + t - 1) - (t - 1)) ^ 2 =
        (k - g - t + 2) * g ^ 2 := by ring
    have h₃ : (k + 1 - η) * (η - (t - 1)) ^ 2 =
        (k - η + 1) * (η - t + 1) ^ 2 := by ring
    rw [h₁, h₂, h₃, min_eq_left hcomp] at h
    exact le_trans h (hLlow hη)
  · have hη' : g + t - 1 ≤ η := le_of_lt (lt_of_not_ge hη)
    have h := lemma_A_2_3 (g + t - 1) k (g + t - 1) k η
      le_rfl hη' hhi le_rfl
    have h₁ : (k + 1 - (g + t - 1)) *
        ((g + t - 1) - ((g + t - 1) - 1)) ^ 2 = k - g - t + 2 := by ring
    have h₂ : (k + 1 - k) * (k - ((g + t - 1) - 1)) ^ 2 =
        (k - g - t + 2) ^ 2 := by ring
    have h₃ : (k + 1 - η) * (η - ((g + t - 1) - 1)) ^ 2 =
        (k - η + 1) * (η - g - t + 2) ^ 2 := by ring
    have hD : k - g - t + 2 ≤ (k - g - t + 2) ^ 2 := by
      have ha : 0 ≤ k - g - t + 2 := by linarith only [hcut]
      have hb : 0 ≤ k - g - t + 2 - 1 := by linarith only [hcut]
      have hn := mul_nonneg ha hb
      nlinarith only [hn]
    rw [h₁, h₂, h₃, min_eq_left hD] at h
    calc
      (k - g) * (g - t + 2) ^ 2 ≤ (k - g - t + 2) * g ^ 2 := hcomp
      _ ≤ ((k - η + 1) * (η - g - t + 2) ^ 2) * g ^ 2 :=
        mul_le_mul_of_nonneg_right h (sq_nonneg g)
      _ = (k - η + 1) * ((η - g - t + 2) * g) ^ 2 := by ring
      _ ≤ L := hLhigh hη'

/-- Direct, denominator-free form of the floor-ratio estimate (389). -/
public theorem a2_case2_ratio_bound (k t : ℕ) (ht : 2 ≤ t)
    (hk : 2 * t - 2 ≤ k) :
    (k : ℝ) ≤ (2 * (t : ℝ) - 1) * (((k / 2 : ℕ) : ℝ) - (t : ℝ) + 2) := by
  have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hgN : t ≤ k / 2 + 1 := by omega
  have hparN : k ≤ 2 * (k / 2) + 1 := by omega
  have hgR : (t : ℝ) ≤ ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hgN
  have hparR : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hparN
  have ha : 0 ≤ 2 * (t : ℝ) - 3 := by linarith only [htR]
  have hb : 0 ≤ ((k / 2 : ℕ) : ℝ) - (t : ℝ) + 1 := by linarith only [hgR]
  have hn := mul_nonneg ha hb
  nlinarith only [hn, hparR]

/-- Finish Case 2 for t ≥ 3, from the endpoint lower bound and A.2.2. -/
public theorem a2_case2_scaled (k t : ℕ) (ht : 3 ≤ t)
    (hk : 2 * t - 2 ≤ k) (L : ℝ)
    (hL : ((k : ℝ) - ((k / 2 : ℕ) : ℝ)) *
      (((k / 2 : ℕ) : ℝ) - (t : ℝ) + 2) ^ 2 ≤ L) :
    (k : ℝ) ^ 3 ≤ (8 : ℝ) ^ (t - 1) * L := by
  let G : ℝ := ((k / 2 : ℕ) : ℝ)
  let V : ℝ := G - (t : ℝ) + 2
  let C : ℝ := 2 * (t : ℝ) - 1
  have ht2 : 2 ≤ t := by omega
  have hr : (k : ℝ) ≤ C * V := a2_case2_ratio_bound k t ht2 hk
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hsquare := a2_square_le _ _ hk0 hr
  have hgN : 2 * (k / 2) ≤ k := by omega
  have hgR : 2 * G ≤ (k : ℝ) := by
    dsimp [G]
    exact_mod_cast hgN
  have hkg : (k : ℝ) ≤ 2 * ((k : ℝ) - G) := by linarith only [hgR]
  have hkg0 : 0 ≤ (k : ℝ) - G := by linarith only [hgR, hk0]
  have hpN := lemma_A_2_2 t ht
  have hpR : (((2 * t - 1 : ℕ) : ℝ)) ^ 2 ≤ (2 : ℝ) ^ (3 * t - 4) := by
    exact_mod_cast hpN
  have hc : ((2 * t - 1 : ℕ) : ℝ) = C := by
    dsimp [C]
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * t)] <;> push_cast <;> rfl
  rw [hc] at hpR
  have hpow : (8 : ℝ) ^ (t - 1) = 2 * (2 : ℝ) ^ (3 * t - 4) := by
    calc
      (8 : ℝ) ^ (t - 1) = ((2 : ℝ) ^ 3) ^ (t - 1) := by norm_num
      _ = (2 : ℝ) ^ (3 * (t - 1)) := by rw [pow_mul]
      _ = 2 * (2 : ℝ) ^ (3 * t - 4) := by
        rw [show 3 * (t - 1) = (3 * t - 4) + 1 by omega, pow_succ]
        ring
  have hc2 : 2 * C ^ 2 ≤ (8 : ℝ) ^ (t - 1) := by
    rw [hpow]
    exact mul_le_mul_of_nonneg_left hpR (by norm_num)
  have hL' : ((k : ℝ) - G) * V ^ 2 ≤ L := hL
  calc
    (k : ℝ) ^ 3 = (k : ℝ) * (k : ℝ) ^ 2 := by ring
    _ ≤ (2 * ((k : ℝ) - G)) * (k : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hkg (sq_nonneg _)
    _ ≤ (2 * ((k : ℝ) - G)) * (C * V) ^ 2 :=
      mul_le_mul_of_nonneg_left hsquare (by linarith only [hkg0])
    _ = (2 * C ^ 2) * (((k : ℝ) - G) * V ^ 2) := by ring
    _ ≤ (8 : ℝ) ^ (t - 1) * (((k : ℝ) - G) * V ^ 2) :=
      mul_le_mul_of_nonneg_right hc2 (mul_nonneg hkg0 (sq_nonneg V))
    _ ≤ (8 : ℝ) ^ (t - 1) * L :=
      mul_le_mul_of_nonneg_left hL' (pow_nonneg (by norm_num) _)

/-- The t = 2 calculation (387): r = 0 and s = 2. -/
public theorem a2_two_terms_scaled (k y z : ℝ) (hk : 2 ≤ k)
    (hs : y + z = k) (hy : y ≤ k / 2) (hz : z ≤ k / 2) :
    k ^ 3 ≤ 8 * (y * z) ^ 2 := by
  have hy' : y = k / 2 := by linarith only [hs, hy, hz]
  have hz' : z = k / 2 := by linarith only [hs, hy, hz]
  rw [hy', hz']
  have hk0 : 0 ≤ k := by linarith only [hk]
  have h := mul_nonneg (pow_nonneg hk0 3) (sub_nonneg.mpr hk)
  nlinarith only [h]

end SiegelMajorant

#print axioms SiegelMajorant.a2_case1_scaled
#print axioms SiegelMajorant.a2_case2_endpoint_bound
#print axioms SiegelMajorant.a2_case2_ratio_bound
#print axioms SiegelMajorant.a2_case2_scaled
#print axioms SiegelMajorant.a2_two_terms_scaled
