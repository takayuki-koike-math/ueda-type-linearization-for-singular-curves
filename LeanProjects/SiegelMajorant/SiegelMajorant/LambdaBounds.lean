module

public import SiegelMajorant.ChainProducts
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The exponential majorant Lambda

Koike's lecture notes, version 1.2, pp. 212, 214, equations (72) and (73).
The quotient notation is equivalent to the negative real power in the notes.
All estimates here concern positive indices; the value at zero is irrelevant.
-/

namespace SiegelMajorant

/-- N₂ = 2^(5α+1), with real exponent. -/
@[expose] public noncomputable def majorantN2 (α : ℝ) : ℝ :=
  (2 : ℝ) ^ (5 * α + 1)

/-- Lambda from the notes, written with a positive-power denominator. -/
@[expose] public noncomputable def lambdaMajorant (α : ℝ) (n : ℕ) : ℝ :=
  majorantN2 α ^ (n - 1) / (n : ℝ) ^ (2 * α)

public theorem lambda_formula (α : ℝ) (n : ℕ) :
    lambdaMajorant α n = (n : ℝ) ^ (-(2 * α)) * majorantN2 α ^ (n - 1) := by
  rw [lambdaMajorant, Real.rpow_neg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ)),
    div_eq_mul_inv]
  ac_rfl

public theorem lambda_one (α : ℝ) : lambdaMajorant α 1 = 1 := by
  simp [lambdaMajorant]

public theorem lambda_pos (α : ℝ) (n : ℕ) (hn : 0 < n) :
    0 < lambdaMajorant α n := by
  unfold lambdaMajorant
  have hN : 0 < majorantN2 α := Real.rpow_pos_of_pos zero_lt_two _
  exact div_pos (pow_pos hN _)
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)

/-- Two-factor version of (72). We clear positive denominators. -/
public theorem lambda_mul_le (α : ℝ) (hα : 0 ≤ α) (j l : ℕ)
    (hj : 0 < j) (hl : 0 < l) :
    lambdaMajorant α j * lambdaMajorant α l ≤ lambdaMajorant α (j + l) := by
  have hjR : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hlR : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hj1 : 1 ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
  have hl1 : 1 ≤ (l : ℝ) := by exact_mod_cast (show 1 ≤ l by omega)
  have hα2 : 0 ≤ 2 * α := by linarith only [hα]
  have hN : 0 < majorantN2 α := Real.rpow_pos_of_pos zero_lt_two _
  have hNle : (2 : ℝ) ^ (2 * α) ≤ majorantN2 α := by
    unfold majorantN2
    have hExp : 2 * α ≤ 5 * α + 1 := by linarith only [hα]
    first
    | exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hExp
    | exact Real.rpow_le_rpow_right (by norm_num : (1 : ℝ) ≤ 2) hExp
  have hbase : ((j + l : ℕ) : ℝ) ≤ 2 * ((j : ℝ) * (l : ℝ)) := by
    rw [Nat.cast_add]
    nlinarith only [hj1, hl1, mul_nonneg (sub_nonneg.mpr hj1) (sub_nonneg.mpr hl1)]
  have hjp := Real.rpow_pos_of_pos hjR (2 * α)
  have hlp := Real.rpow_pos_of_pos hlR (2 * α)
  have hklR : 0 < ((j + l : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hklp := Real.rpow_pos_of_pos hklR (2 * α)
  have hden : ((j + l : ℕ) : ℝ) ^ (2 * α) ≤
      majorantN2 α * ((j : ℝ) ^ (2 * α) * (l : ℝ) ^ (2 * α)) := by
    calc
      _ ≤ (2 * ((j : ℝ) * (l : ℝ))) ^ (2 * α) :=
        Real.rpow_le_rpow (Nat.cast_nonneg (j + l)) hbase hα2
      _ = (2 : ℝ) ^ (2 * α) * ((j : ℝ) ^ (2 * α) * (l : ℝ) ^ (2 * α)) := by
        rw [Real.mul_rpow zero_le_two (mul_nonneg hjR.le hlR.le),
          Real.mul_rpow hjR.le hlR.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right hNle (mul_pos hjp hlp).le
  simp only [lambdaMajorant, div_mul_div_comm, ← pow_add]
  have hindex : j + l - 1 = (j - 1 + (l - 1)) + 1 := by omega
  rw [hindex, pow_succ (majorantN2 α) (j - 1 + (l - 1))]
  apply (div_le_div_iff₀ (mul_pos hjp hlp) hklp).2
  calc
    _ ≤ majorantN2 α ^ (j - 1 + (l - 1)) *
        (majorantN2 α * ((j : ℝ) ^ (2 * α) * (l : ℝ) ^ (2 * α))) :=
      mul_le_mul_of_nonneg_left hden (pow_pos hN _).le
    _ = _ := by ac_rfl

/-- The product of a nonnegative sequence bounded by Lambda is bounded by
Lambda at the sum of a nonempty list of positive indices (equation (73)). -/
public theorem lambda_block_bound (α : ℝ) (hα : 0 ≤ α) (δ : ℕ → ℝ)
    (xs : List ℕ) (hne : xs ≠ []) (hpos : ∀ n ∈ xs, 0 < n)
    (hδ : ∀ n ∈ xs, 0 ≤ δ n ∧ δ n ≤ lambdaMajorant α n) :
    vertexProduct δ xs ≤ lambdaMajorant α xs.sum := by
  induction xs with
  | nil => exact (hne rfl).elim
  | cons a xs ih =>
    have ha := hpos a (by simp)
    have hda := hδ a (by simp)
    cases xs with
    | nil => simpa [vertexProduct] using hda.2
    | cons b bs =>
      have hposTail : ∀ n ∈ b :: bs, 0 < n :=
        fun n hn => hpos n (List.mem_cons_of_mem a hn)
      have hδTail : ∀ n ∈ b :: bs, 0 ≤ δ n ∧ δ n ≤ lambdaMajorant α n :=
        fun n hn => hδ n (List.mem_cons_of_mem a hn)
      have hb := hposTail b (by simp)
      have hs : 0 < (b :: bs).sum := by
        rw [List.sum_cons]
        omega
      have hi := ih (by simp) hposTail hδTail
      -- Use the tail sum as a single index before applying (72).
      change δ a * vertexProduct δ (b :: bs) ≤ lambdaMajorant α (a + (b :: bs).sum)
      calc
        _ ≤ δ a * lambdaMajorant α (b :: bs).sum :=
          mul_le_mul_of_nonneg_left hi hda.1
        _ ≤ lambdaMajorant α a * lambdaMajorant α (b :: bs).sum :=
          mul_le_mul_of_nonneg_right hda.2 (lambda_pos α _ hs).le
        _ ≤ _ := lambda_mul_le α hα a _ ha hs

/-- Equation (72), for any nonempty finite list of positive indices. -/
public theorem lambda_list_bound (α : ℝ) (hα : 0 ≤ α) (xs : List ℕ)
    (hne : xs ≠ []) (hpos : ∀ n ∈ xs, 0 < n) :
    vertexProduct (lambdaMajorant α) xs ≤ lambdaMajorant α xs.sum := by
  exact lambda_block_bound α hα (lambdaMajorant α) xs hne hpos
    (fun n hn => ⟨(lambda_pos α n (hpos n hn)).le, le_rfl⟩)

end SiegelMajorant

#print axioms SiegelMajorant.lambda_formula
#print axioms SiegelMajorant.lambda_one
#print axioms SiegelMajorant.lambda_pos
#print axioms SiegelMajorant.lambda_mul_le
#print axioms SiegelMajorant.lambda_block_bound
#print axioms SiegelMajorant.lambda_list_bound
