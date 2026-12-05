module

public import SiegelMajorant.DeltaProductAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The exponential estimate (Lemma II.1.7)

Koike's lecture notes v1.2, pp. 217–218. We combine (78)–(82),
keeping the original real exponent and constant. All denominators are
cleared using positive factors. No bound on the recursively defined
sequence is assumed in the final theorem.
-/

namespace SiegelMajorant

private theorem natpow_rpow_aux (a α : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    (a ^ n) ^ α = (a ^ α) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Real.mul_rpow (pow_nonneg ha n) ha, ih, pow_succ]

/-- The constant relation used on p. 218. -/
public theorem majorant_constants (α : ℝ) :
    (2 : ℝ) ^ (2 * α + 1) * (8 : ℝ) ^ α = majorantN2 α := by
  have h8 : (8 : ℝ) ^ α = (2 : ℝ) ^ (3 * α) := by
    calc
      _ = ((2 : ℝ) ^ (3 : ℕ)) ^ α := by norm_num
      _ = _ := by
        simpa only [Nat.cast_ofNat] using
          (Real.rpow_natCast_mul (x := (2 : ℝ)) zero_le_two 3 α).symm
  rw [h8, ← Real.rpow_add zero_lt_two]
  unfold majorantN2
  congr 1 <;> ring

/-- A denominator-cleared version of the final scalar estimate. -/
public theorem delta_scalar_close (α : ℝ) (hα : 0 ≤ α)
    (k r s : ℕ) (hk : 2 ≤ k) (hs : 2 ≤ s) (ht : r + s ≤ k)
    (D z : ℝ) (hD : 0 < D) (hz : 0 ≤ z)
    (hcomb : (k : ℝ) ^ 3 ≤ (8 : ℝ) ^ (r + s - 1) * D)
    (hscaled : z * D ^ α ≤
      ((2 : ℝ) ^ (2 * α + 1)) ^ (r + 1) * ((k - 1 : ℕ) : ℝ) ^ α *
        majorantN2 α ^ (k - (r + s))) :
    z ≤ lambdaMajorant α k := by
  let K : ℝ := (k : ℝ)
  let A : ℝ := K ^ α
  let B : ℝ := (2 : ℝ) ^ (2 * α + 1)
  let C : ℝ := (8 : ℝ) ^ α
  let N : ℝ := majorantN2 α
  let m : ℕ := r + s - 1
  let l : ℕ := k - (r + s)
  have hK : 0 < K := Nat.cast_pos.mpr (by omega)
  have hA : 0 < A := Real.rpow_pos_of_pos hK α
  have hB : 0 < B := Real.rpow_pos_of_pos zero_lt_two _
  have hC : 0 < C := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 8) α
  have hN : 0 < N := Real.rpow_pos_of_pos zero_lt_two _
  have hBC : B * C = N := majorant_constants α
  have hB1 : 1 ≤ B := by
    change (1 : ℝ) ≤ (2 : ℝ) ^ (2 * α + 1)
    calc
      1 = (2 : ℝ) ^ (0 : ℝ) := by simp
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hα])
  have hconst : B ^ (r + 1) * C ^ m ≤ N ^ m := by
    calc
      _ ≤ B ^ m * C ^ m := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hB1 (show r + 1 ≤ m by dsimp [m]; omega)) (pow_nonneg hC.le _)
      _ = (B * C) ^ m := (mul_pow B C m).symm
      _ = _ := by rw [hBC]
  have hpow : A ^ 3 ≤ C ^ m * D ^ α := by
    have h := Real.rpow_le_rpow (pow_nonneg hK.le 3) hcomb hα
    change (K ^ (3 : ℕ)) ^ α ≤ ((8 : ℝ) ^ m * D) ^ α at h
    rw [natpow_rpow_aux K α hK.le 3,
      Real.mul_rpow (pow_nonneg (by norm_num : (0 : ℝ) ≤ 8) m) hD.le,
      natpow_rpow_aux 8 α (by norm_num) m] at h
    exact h
  have hkm : ((k - 1 : ℕ) : ℝ) ≤ K := by
    change ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ)
    exact_mod_cast (Nat.sub_le k 1)
  have hkmPow : ((k - 1 : ℕ) : ℝ) ^ α ≤ A :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hkm hα
  have hscaled' : z * D ^ α ≤ B ^ (r + 1) * A * N ^ l := by
    calc
      _ ≤ B ^ (r + 1) * ((k - 1 : ℕ) : ℝ) ^ α * N ^ l := hscaled
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hkmPow (pow_nonneg hB.le _)) (pow_nonneg hN.le _)
  have hexp : m + l = k - 1 := by dsimp [m, l]; omega
  have hlast : z * A ^ 3 ≤ N ^ (k - 1) * A := by
    calc
      _ ≤ z * (C ^ m * D ^ α) := mul_le_mul_of_nonneg_left hpow hz
      _ = (z * D ^ α) * C ^ m := by ring
      _ ≤ (B ^ (r + 1) * A * N ^ l) * C ^ m :=
        mul_le_mul_of_nonneg_right hscaled' (pow_nonneg hC.le _)
      _ = (B ^ (r + 1) * C ^ m) * (N ^ l * A) := by ring
      _ ≤ N ^ m * (N ^ l * A) :=
        mul_le_mul_of_nonneg_right hconst (mul_nonneg (pow_nonneg hN.le _) hA.le)
      _ = N ^ (k - 1) * A := by rw [← hexp, pow_add]; ring
  have hc : z * A ^ 2 ≤ N ^ (k - 1) := by
    have hmul : (z * A ^ 2) * A ≤ N ^ (k - 1) * A := by
      calc
        (z * A ^ 2) * A = z * A ^ 3 := by ring
        _ ≤ _ := hlast
    apply le_of_not_gt
    intro hgt
    exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_right hgt hA)
  have hA2 : K ^ (2 * α) = A ^ 2 := by
    change K ^ (2 * α) = (K ^ α) ^ (2 : ℕ)
    rw [two_mul, Real.rpow_add hK, pow_two]
  change z ≤ N ^ (k - 1) / K ^ (2 * α)
  rw [hA2]
  exact (le_div_iff₀ (pow_pos hA 2)).2 hc

/-- The induction step, combining the verified spine inequalities. -/
public theorem delta_bound_step (e : ℕ → ℝ) (α : ℝ) (hα : 0 ≤ α)
    (he : ∀ j : ℕ, 0 < j → 0 < e j)
    (hlower : ∀ j : ℕ, 0 < j → (2 * (j : ℝ)) ^ (-α) ≤ e j)
    (hsub : ∀ p q : ℕ, q < p → 0 < q → e (p - q) ≤ e p + e q)
    (k : ℕ) (hk : 2 ≤ k)
    (hδ : ∀ j : ℕ, 0 < j → j < k → deltaSequence e j ≤ lambdaMajorant α j) :
    deltaSequence e k ≤ lambdaMajorant α k := by
  obtain ⟨d⟩ := delta_iteration_root e k hk
  let xs := spineGapsFrom k d.tail
  let ys := d.finalBlock
  let D := spineNatProduct xs * spineNatProduct ys ^ 2
  let B : ℝ := (2 : ℝ) ^ (2 * α + 1)
  let W := vertexProduct (fun j : ℕ => (j : ℝ) ^ α) xs
  let U := vertexProduct (lambdaMajorant α) xs
  let V := vertexProduct (lambdaMajorant α) ys
  let Q := blockProduct (deltaSequence e) d.blocks * vertexProduct (deltaSequence e) ys
  let P := vertexProduct (fun j : ℕ => 1 / e (j - 1)) (k :: d.tail)
  have hx : ∀ j ∈ xs, 0 < j := spineGapsFrom_pos k d.tail d.chain_order
  have hy : ∀ j ∈ ys, 0 < j := fun j hj => (d.final_small j hj).1
  have hD : 0 < D := mul_pos (spineNatProduct_pos xs hx) (pow_pos (spineNatProduct_pos ys hy) 2)
  have hlen : xs.length = d.tail.length := spineGapsFrom_length k d.tail
  have hsum : xs.sum + ys.sum = k := d.total_sum
  have hcount : d.tail.length + ys.length ≤ k := by
    have hxl := delta_length_le_sum xs hx
    have hyl := delta_length_le_sum ys hy
    omega
  have hP := spine_reciprocal_bound e α hα he hlower hsub k hk d
  have hQ := spine_lambda_bound e α hα he k hk hδ d
  have hP' : P ≤ B ^ (d.tail.length + 1) * ((k - 1 : ℕ) : ℝ) ^ α * W := hP
  have hQ' : Q ≤ U * V := hQ
  have hQ0 : 0 ≤ Q := mul_nonneg
    (spine_block_nonneg (deltaSequence e) d.blocks (fun j => (deltaSequence_pos e he j).le))
    (spine_vertex_nonneg (deltaSequence e) ys (fun j _ => (deltaSequence_pos e he j).le))
  have hB : 0 < B := Real.rpow_pos_of_pos zero_lt_two _
  have hkR : 0 < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hW : 0 ≤ W := spine_vertex_nonneg _ xs (fun j hj =>
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hx j hj)) α).le)
  have hR0 : 0 ≤ B ^ (d.tail.length + 1) * ((k - 1 : ℕ) : ℝ) ^ α * W :=
    mul_nonneg (mul_nonneg (pow_nonneg hB.le _) (Real.rpow_pos_of_pos hkR α).le) hW
  have hfact : deltaSequence e k = P * Q := by
    calc
      _ = P * blockProduct (deltaSequence e) d.blocks * vertexProduct (deltaSequence e) ys := d.factorization
      _ = _ := by change _ = P * (blockProduct (deltaSequence e) d.blocks * vertexProduct (deltaSequence e) ys); ring
  have hprod : deltaSequence e k ≤ B ^ (d.tail.length + 1) * ((k - 1 : ℕ) : ℝ) ^ α * W * (U * V) := by
    rw [hfact]
    exact mul_le_mul hP' hQ' hQ0 hR0
  have halg : (W * U * V) * D ^ α = majorantN2 α ^ (k - (d.tail.length + ys.length)) := by
    have h := lambda_weighted_product_clear α xs ys hx hy
    change (W * U * V) * D ^ α = _ at h
    rw [hsum, hlen] at h
    exact h
  have hscaled : deltaSequence e k * D ^ α ≤
      B ^ (d.tail.length + 1) * ((k - 1 : ℕ) : ℝ) ^ α * majorantN2 α ^ (k - (d.tail.length + ys.length)) := by
    calc
      _ ≤ (B ^ (d.tail.length + 1) * ((k - 1 : ℕ) : ℝ) ^ α * W * (U * V)) * D ^ α :=
        mul_le_mul_of_nonneg_right hprod (Real.rpow_pos_of_pos hD α).le
      _ = (B ^ (d.tail.length + 1) * ((k - 1 : ℕ) : ℝ) ^ α) * ((W * U * V) * D ^ α) := by ring
      _ = _ := by rw [halg]
  exact delta_scalar_close α hα k d.tail.length ys.length hk d.final_length hcount D
    (deltaSequence e k) hD (deltaSequence_pos e he k).le
    (spine_combinatorial_bound e k d) hscaled

/-- Lemma II.1.7, for the sequence actually constructed by well-founded recursion. -/
public theorem lemma_II_1_7 (e : ℕ → ℝ) (α : ℝ)
    (he : ∀ j : ℕ, 0 < j → 0 < e j)
    (hlower : ∀ j : ℕ, 0 < j → (2 * (j : ℝ)) ^ (-α) ≤ e j)
    (hsub : ∀ p q : ℕ, q < p → 0 < q → e (p - q) ≤ e p + e q)
    (hα : 0 < α) (k : ℕ) (hk : 0 < k) :
    deltaSequence e k ≤ (k : ℝ) ^ (-(2 * α)) * ((2 : ℝ) ^ (5 * α + 1)) ^ (k - 1) := by
  have h : ∀ n : ℕ, 0 < n → deltaSequence e n ≤ lambdaMajorant α n := by
    intro n
    refine Nat.lt_wfRel.wf.induction
      (C := fun n : ℕ => 0 < n → deltaSequence e n ≤ lambdaMajorant α n) n (fun n ih => ?_)
    intro hn
    by_cases h1 : n = 1
    · subst n
      rw [deltaSequence_one, lambda_one]
    · exact delta_bound_step e α hα.le he hlower hsub n (by omega)
        (fun j hj hjn => ih j hjn hj)
  have hb := h k hk
  rw [lambda_formula] at hb
  exact hb

end SiegelMajorant

#print axioms SiegelMajorant.majorant_constants
#print axioms SiegelMajorant.delta_scalar_close
#print axioms SiegelMajorant.delta_bound_step
#print axioms SiegelMajorant.lemma_II_1_7
