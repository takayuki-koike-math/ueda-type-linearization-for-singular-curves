module

public import SiegelMajorant.ChainProducts

/-!
# Selection of a least weight and local deletion bounds

Preparatory lemmas for the induction in Lemma II.1.6 of Koike's
lecture notes, version 1.2, p. 213. The exponent remains real.
-/

namespace SiegelMajorant

/-- A nonempty list can be split at an entry of least weight. -/
public theorem exists_least_split (f : ℕ → ℝ) (xs : List ℕ)
    (hne : xs ≠ []) :
    ∃ (pre : List ℕ) (b : ℕ) (post : List ℕ),
      xs = pre ++ b :: post ∧ ∀ a ∈ xs, f b ≤ f a := by
  induction xs with
  | nil => exact (hne rfl).elim
  | cons a xs ih =>
    by_cases h : xs = []
    · subst xs
      refine ⟨[], a, [], rfl, ?_⟩
      intro c hc
      have hc' : c = a := by simpa using hc
      subst c
      exact le_refl _
    · obtain ⟨pre, b, post, hs, hm⟩ := ih h
      rcases le_total (f a) (f b) with hab | hba
      · refine ⟨[], a, xs, rfl, ?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with hc | hc
        · subst c
          exact le_refl _
        · exact le_trans hab (hm c hc)
      · refine ⟨a :: pre, b, post, ?_, ?_⟩
        · change a :: xs = a :: (pre ++ b :: post)
          rw [hs]
        · intro c hc
          rcases List.mem_cons.mp hc with hc | hc
          · subst c
            exact hba
          · exact hm c hc

/-- The gap weight along a decreasing pair. -/
public theorem gapWeight_desc (α : ℝ) (p q : ℕ) (h : q ≤ p) :
    gapWeight α p q = ((p : ℝ) - (q : ℝ)) ^ α := by
  unfold gapWeight
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

/-- The anchor 0 gives the initial factor in (69). -/

public theorem gapWeight_anchor (α : ℝ) (p : ℕ) :
    gapWeight α 0 p = (p : ℝ) ^ α := by
  have hp : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
  simp only [gapWeight, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hp]


/-- Express the neighboring-pair estimate using the real difference. -/
public theorem pair_min_real_gap
    (e : ℕ → ℝ) (α : ℝ)
    (he : ∀ n : ℕ, 0 < n → 0 < e n)
    (hlower : ∀ n : ℕ, 0 < n → (2 * (n : ℝ)) ^ (-α) ≤ e n)
    (hsub : ∀ p q : ℕ, q < p → 0 < q → e (p - q) ≤ e p + e q)
    (p q : ℕ) (hpq : q < p) (hq : 0 < q) :
    min (1 / e p) (1 / e q) ≤ 2 * (2 * ((p : ℝ) - (q : ℝ))) ^ α := by
  have h := neighbor_min_bound e α he hlower hsub p q hpq hq
  rw [Nat.cast_sub hpq.le] at h
  exact h

/-- Absorb the factor 2 into the constant N₁ of Lemma II.1.6. -/
public theorem scaled_gap_bound (d α : ℝ) (hd : 0 ≤ d) (hα : 0 ≤ α) :
    2 * (2 * d) ^ α ≤ (2 : ℝ) ^ (2 * α + 1) * d ^ α := by
  have hc : (2 : ℝ) ^ (2 * α + 1) = 2 * (2 : ℝ) ^ α * (2 : ℝ) ^ α := by
    rw [two_mul, Real.rpow_add zero_lt_two (α + α) 1,
      Real.rpow_add zero_lt_two α α, Real.rpow_one]
    ac_rfl
  have htwo : (1 : ℝ) ≤ (2 : ℝ) ^ α := by
    have h := Real.rpow_le_rpow (zero_le_one : (0 : ℝ) ≤ 1)
      (one_le_two : (1 : ℝ) ≤ 2) hα
    simpa only [Real.one_rpow] using h
  have hk : 0 ≤ 2 * (2 : ℝ) ^ α :=
    mul_nonneg zero_le_two (Real.rpow_nonneg zero_le_two α)
  have hcoef : 2 * (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (2 * α + 1) := by
    rw [hc]
    calc
      2 * (2 : ℝ) ^ α = (2 * (2 : ℝ) ^ α) * 1 := (mul_one _).symm
      _ ≤ (2 * (2 : ℝ) ^ α) * (2 : ℝ) ^ α :=
        mul_le_mul_of_nonneg_left htwo hk
  rw [Real.mul_rpow zero_le_two hd, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hd α)

/-- Deleting the only vertex. -/
public theorem singleton_delete_cost (b : ℕ) (α z : ℝ)
    (hα : 0 ≤ α) (hz : z ≤ (2 * (b : ℝ)) ^ α) :
    z ≤ (2 : ℝ) ^ (2 * α + 1) * gapWeight α 0 b := by
  rw [gapWeight_anchor]
  have hb : 0 ≤ (b : ℝ) := Nat.cast_nonneg b
  calc
    z ≤ (2 * (b : ℝ)) ^ α := hz
    _ = 1 * (2 * (b : ℝ)) ^ α := (one_mul _).symm
    _ ≤ 2 * (2 * (b : ℝ)) ^ α :=
      mul_le_mul_of_nonneg_right one_le_two
        (Real.rpow_nonneg (mul_nonneg zero_le_two hb) α)
    _ ≤ (2 : ℝ) ^ (2 * α + 1) * (b : ℝ) ^ α := scaled_gap_bound _ _ hb hα

/-- Deleting the first vertex of a chain with at least two entries. -/
public theorem head_delete_cost (b c : ℕ) (α z : ℝ)
    (hbc : c < b) (hα : 0 ≤ α) (hz0 : 0 ≤ z)
    (hz : z ≤ 2 * (2 * ((b : ℝ) - (c : ℝ))) ^ α) :
    z * gapWeight α 0 c ≤
      (2 : ℝ) ^ (2 * α + 1) * gapWeight α 0 b * gapWeight α b c := by
  rw [gapWeight_anchor α c, gapWeight_anchor α b, gapWeight_desc α b c hbc.le]
  have hd : 0 ≤ (b : ℝ) - (c : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hbc.le)
  have hz' := le_trans hz (scaled_gap_bound _ _ hd hα)
  calc
    z * (c : ℝ) ^ α ≤ z * (b : ℝ) ^ α :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg c) (Nat.cast_le.mpr hbc.le) hα) hz0
    _ ≤ ((2 : ℝ) ^ (2 * α + 1) * ((b : ℝ) - (c : ℝ)) ^ α) * (b : ℝ) ^ α :=
      mul_le_mul_of_nonneg_right hz' (Real.rpow_nonneg (Nat.cast_nonneg b) α)
    _ = _ := by ac_rfl

/-- Deleting the last vertex. -/
public theorem tail_delete_cost (a b : ℕ) (α z : ℝ)
    (hab : b < a) (hα : 0 ≤ α)
    (hz : z ≤ 2 * (2 * ((a : ℝ) - (b : ℝ))) ^ α) :
    z ≤ (2 : ℝ) ^ (2 * α + 1) * gapWeight α a b := by
  rw [gapWeight_desc α a b hab.le]
  exact le_trans hz (scaled_gap_bound _ _ (sub_nonneg.mpr (Nat.cast_le.mpr hab.le)) hα)

/-- Deleting an interior vertex merges two gaps. -/
public theorem interior_delete_cost (a b c : ℕ) (α z : ℝ)
    (hab : b < a) (hbc : c < b) (hα : 0 ≤ α)
    (hza : z ≤ 2 * (2 * ((a : ℝ) - (b : ℝ))) ^ α)
    (hzb : z ≤ 2 * (2 * ((b : ℝ) - (c : ℝ))) ^ α) :
    z * gapWeight α a c ≤
      (2 : ℝ) ^ (2 * α + 1) * gapWeight α a b * gapWeight α b c := by
  rw [gapWeight_desc α a c (le_trans hbc.le hab.le),
    gapWeight_desc α a b hab.le, gapWeight_desc α b c hbc.le]
  have ha : 0 < (a : ℝ) - (b : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hab)
  have hb : 0 < (b : ℝ) - (c : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hbc)
  have h := gap_removal_bound _ _ α z ha hb hα hza hzb
  rw [sub_add_sub_cancel] at h
  exact h

end SiegelMajorant

#print axioms SiegelMajorant.exists_least_split
#print axioms SiegelMajorant.gapWeight_desc
#print axioms SiegelMajorant.gapWeight_anchor
#print axioms SiegelMajorant.pair_min_real_gap
#print axioms SiegelMajorant.scaled_gap_bound
#print axioms SiegelMajorant.singleton_delete_cost
#print axioms SiegelMajorant.head_delete_cost
#print axioms SiegelMajorant.tail_delete_cost
#print axioms SiegelMajorant.interior_delete_cost
