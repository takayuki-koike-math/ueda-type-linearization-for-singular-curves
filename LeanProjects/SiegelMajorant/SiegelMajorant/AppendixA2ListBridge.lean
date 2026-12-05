module

public import SiegelMajorant.AppendixA2Cases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Connecting the list product estimates to the numerical cases

Koike's lecture notes, version 1.2, Appendix A.2, pp. 784–787.
The integer sum and floor conditions are supplied explicitly in this list
formulation. A subsequent indexed formulation will derive them from the
original positive-integer hypotheses of Lemma II.1.4.
-/

namespace SiegelMajorant

/-- Multiplication of two lower bounds, with the second factor squared. -/
private theorem a2_mul_sq_le (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hax : a ≤ x) (hby : b ≤ y) : a * b ^ 2 ≤ x * y ^ 2 := by
  have hx : 0 ≤ x := le_trans ha hax
  have hy : 0 ≤ y := le_trans hb hby
  have hs : b ^ 2 ≤ y ^ 2 := by
    have h := mul_nonneg (sub_nonneg.mpr hby) (add_nonneg hy hb)
    nlinarith only [h]
  calc
    a * b ^ 2 ≤ x * b ^ 2 := mul_le_mul_of_nonneg_right hax (sq_nonneg b)
    _ ≤ x * y ^ 2 := mul_le_mul_of_nonneg_left hs hx

/-- If the total number of terms is two, both are in the y-list. -/
public theorem a2_list_two_terms (k : ℕ) (xs ys : List ℝ)
    (hs : 2 ≤ ys.length) (ht : xs.length + ys.length = 2)
    (hkSum : (k : ℝ) = xs.sum + ys.sum)
    (hy : ∀ y ∈ ys, 1 ≤ y ∧ y ≤ ((k / 2 : ℕ) : ℝ)) :
    (k : ℝ) ^ 3 ≤ 8 * (xs.prod * ys.prod ^ 2) := by
  have hxlen : xs.length = 0 := by omega
  have hylen : ys.length = 2 := by omega
  have hgN : 2 * (k / 2) ≤ k := by omega
  have hgR : 2 * ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgN
  cases xs with
  | cons a xs => simp at hxlen
  | nil =>
    cases ys with
    | nil => simp at hylen
    | cons y ys =>
      cases ys with
      | nil => simp at hylen
      | cons z zs =>
        cases zs with
        | cons w ws => simp at hylen
        | nil =>
          have hy' := hy y (by simp)
          have hz' := hy z (by simp)
          have hsum : y + z = (k : ℝ) := by
            simpa using hkSum.symm
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by linarith only [hsum, hy'.1, hz'.1]
          have hyl : y ≤ (k : ℝ) / 2 := by linarith only [hgR, hy'.2]
          have hzl : z ≤ (k : ℝ) / 2 := by linarith only [hgR, hz'.2]
          simpa using a2_two_terms_scaled (k : ℝ) y z hk2 hsum hyl hzl

/-- The list formulation of (62), with the positive denominator cleared.
The floor bounds are the integer consequences of the original half-sum
conditions, to be proved in the indexed formulation. -/
public theorem a2_list_scaled (k : ℕ) (xs ys : List ℝ)
    (hs : 2 ≤ ys.length)
    (hx : ∀ x ∈ xs, 1 ≤ x)
    (hy : ∀ y ∈ ys, 1 ≤ y ∧ y ≤ ((k / 2 : ℕ) : ℝ))
    (hkSum : (k : ℝ) = xs.sum + ys.sum)
    (hys : ((k / 2 : ℕ) : ℝ) + 1 ≤ ys.sum) :
    (k : ℝ) ^ 3 ≤ (8 : ℝ) ^ (xs.length + ys.length - 1) *
      (xs.prod * ys.prod ^ 2) := by
  let t : ℕ := xs.length + ys.length
  let G : ℝ := ((k / 2 : ℕ) : ℝ)
  let η : ℝ := (xs.length : ℝ) + ys.sum
  let L : ℝ := xs.prod * ys.prod ^ 2
  change (k : ℝ) ^ 3 ≤ (8 : ℝ) ^ (t - 1) * L
  have ht : 2 ≤ t := by dsimp [t]; omega
  have htr : (t : ℝ) = (xs.length : ℝ) + (ys.length : ℝ) := by simp [t, Nat.cast_add]
  have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hxsum := list_length_le_sum xs hx
  have hylower : ∀ y ∈ ys, (1 : ℝ) ≤ y := fun y hm => (hy y hm).1
  have hysum := list_length_le_sum ys hylower
  have hxprod : 1 ≤ xs.prod := by linarith only [list_prod_ge_excess xs hx, hxsum]
  have hyprod : 1 ≤ ys.prod := by linarith only [list_prod_ge_excess ys hylower, hysum]
  have hLone : 1 ≤ L := by
    have h := a2_mul_sq_le 1 1 xs.prod ys.prod (by norm_num) (by norm_num) hxprod hyprod
    simpa [L] using h
  by_cases htEq : t = 2
  · have h := a2_list_two_terms k xs ys hs (show xs.length + ys.length = 2 from htEq) hkSum hy
    simpa [htEq, L] using h
  · have ht3 : 3 ≤ t := by omega
    by_cases hkSmall : k < 2 * t - 2
    · exact a2_case1_scaled k t ht hkSmall L hLone
    · have hkLarge : 2 * t - 2 ≤ k := le_of_not_gt hkSmall
      have hgN : t ≤ k / 2 + 1 := by omega
      have hgR : (t : ℝ) ≤ G + 1 := by
        dsimp [G]
        exact_mod_cast hgN
      have hgt : (t : ℝ) - 1 ≤ G := by linarith only [hgR]
      have hg1 : 1 ≤ G := by linarith only [hgt, htR]
      have hg2N : 2 * (k / 2) ≤ k := by omega
      have hg2R : 2 * G ≤ (k : ℝ) := by
        dsimp [G]
        exact_mod_cast hg2N
      have hkg : G ≤ (k : ℝ) - G := by linarith only [hg2R]
      have hlo : G + 1 ≤ η := by
        have hx0 : 0 ≤ (xs.length : ℝ) := Nat.cast_nonneg _
        dsimp [η, G]
        linarith only [hx0, hys]
      have hhi : η ≤ (k : ℝ) := by
        dsimp [η]
        linarith only [hxsum, hkSum]
      have hcut : G + (t : ℝ) - 1 ≤ (k : ℝ) := by linarith only [hgt, hg2R]
      have hηt : (t : ℝ) ≤ η := by
        rw [htr]
        dsimp [η]
        linarith only [hysum]
      have hX : (k : ℝ) - η + 1 ≤ xs.prod := by
        dsimp [η]
        linarith only [lemma_A_2_4_ii xs ys hx, hkSum]
      have hX0 : 0 ≤ (k : ℝ) - η + 1 := by linarith only [hhi]
      have hlow : η ≤ G + (t : ℝ) - 1 →
          ((k : ℝ) - η + 1) * (η - (t : ℝ) + 1) ^ 2 ≤ L := by
        intro _
        have hY : η - (t : ℝ) + 1 ≤ ys.prod := by
          rw [htr]
          exact lemma_A_2_4_iii_low xs ys hylower
        have hY0 : 0 ≤ η - (t : ℝ) + 1 := by linarith only [hηt]
        exact a2_mul_sq_le _ _ _ _ hX0 hY0 hX hY
      have hhigh : G + (t : ℝ) - 1 ≤ η →
          ((k : ℝ) - η + 1) * ((η - G - (t : ℝ) + 2) * G) ^ 2 ≤ L := by
        intro hη
        have hY : (η - G - (t : ℝ) + 2) * G ≤ ys.prod := by
          rw [htr]
          exact lemma_A_2_4_iii_high G hg1 xs ys hy
        have ha : 0 ≤ η - G - (t : ℝ) + 2 := by linarith only [hη]
        have hb : 0 ≤ G := by linarith only [hg1]
        exact a2_mul_sq_le _ _ _ _ hX0 (mul_nonneg ha hb) hX hY
      have hend := a2_case2_endpoint_bound (k : ℝ) G (t : ℝ) η L
        htR hgt hkg hlo hhi hcut hlow hhigh
      exact a2_case2_scaled k t ht3 hkLarge L hend

end SiegelMajorant

#print axioms SiegelMajorant.a2_list_two_terms
#print axioms SiegelMajorant.a2_list_scaled
