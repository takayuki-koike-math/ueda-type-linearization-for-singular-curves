module

public import SiegelMajorant.GeneralMajorantConvergence
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Coefficients of powers of a formal power series

Koike's lecture notes v1.2, p. 207, Remark II.1.2.
We connect the multiplication of real formal power series in mathlib
with ordered lists of indices. Zero indices are removed using the
vanishing constant coefficient. No analytic convergence is assumed.
The geometric expansion of the denominator in (59) is a later step.
-/

open scoped BigOperators

namespace SiegelMajorant

/-- Ordered lists of length r and sum n, including zero entries. -/
@[expose] public def formalPowerWords : ℕ → ℕ → Finset (List ℕ)
  | 0, n => if n = 0 then {[]} else ∅
  | r + 1, n => (Finset.range (n + 1)).biUnion
      (fun j => (formalPowerWords r (n - j)).image (List.cons j))

/-- The recursive enumeration counts precisely the required lists. -/
public theorem formalPowerWords_mem (r n : ℕ) (xs : List ℕ) :
    xs ∈ formalPowerWords r n ↔ xs.length = r ∧ xs.sum = n := by
  induction r generalizing n xs with
  | zero =>
    by_cases hn : n = 0
    · subst n
      cases xs <;> simp [formalPowerWords]
    · cases xs <;> simp [formalPowerWords, hn, Ne.symm hn]
  | succ r ih =>
    constructor
    · intro h
      rw [formalPowerWords] at h
      obtain ⟨j, hj, hm⟩ := Finset.mem_biUnion.mp h
      obtain ⟨ys, hy, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hl, hs⟩ := (ih (n - j) ys).mp hy
      have hj' := Finset.mem_range.mp hj
      constructor
      · simp [hl]
      · simp only [List.sum_cons]
        omega
    · rintro ⟨hl, hs⟩
      cases xs with
      | nil => simp at hl
      | cons j ys =>
        simp only [List.length_cons] at hl
        simp only [List.sum_cons] at hs
        rw [formalPowerWords]
        apply Finset.mem_biUnion.mpr
        refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
        apply Finset.mem_image.mpr
        exact ⟨ys, (ih (n - j) ys).mpr ⟨by omega, by omega⟩, rfl⟩

/-- A coefficient of A^r is a sum over ordered lists, by Cauchy multiplication. -/
public theorem formal_coeff_pow_words (A : PowerSeries ℝ) (r n : ℕ) :
    PowerSeries.coeff n (A ^ r) =
      ∑ xs ∈ formalPowerWords r n, vertexProduct (fun j => PowerSeries.coeff j A) xs := by
  induction r generalizing n with
  | zero =>
    by_cases hn : n = 0
    · subst n
      simp [formalPowerWords, vertexProduct]
    · simp [formalPowerWords, PowerSeries.coeff_one, hn, Ne.symm hn]
  | succ r ih =>
    have hd : (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint
        (fun j => (formalPowerWords r (n - j)).image (List.cons j)) := by
      intro a ha b hb hab
      apply Finset.disjoint_left.mpr
      intro xs hxa hxb
      obtain ⟨ys, hy, hya⟩ := Finset.mem_image.mp hxa
      obtain ⟨zs, hz, hzb⟩ := Finset.mem_image.mp hxb
      exact hab (List.cons.inj (hya.trans hzb.symm)).1
    rw [pow_succ', PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (fun p : ℕ × ℕ => PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 (A ^ r)) n]
    rw [formalPowerWords, Finset.sum_biUnion hd]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_image (show Set.InjOn (List.cons j) ↑(formalPowerWords r (n - j)) by
      intro x hx y hy hxy
      exact (List.cons.inj hxy).2)]
    simp only [vertexProduct, ← Finset.mul_sum, ← ih]

/-- A product with a zero index vanishes when the zeroth coefficient vanishes. -/
public theorem formal_vertex_zero (a : ℕ → ℝ) (h0 : a 0 = 0)
    (xs : List ℕ) (hx : 0 ∈ xs) : vertexProduct a xs = 0 := by
  induction xs with
  | nil => simp at hx
  | cons j ys ih =>
    rcases List.mem_cons.mp hx with h | h
    · subst j
      simp [vertexProduct, h0]
    · simp [vertexProduct, ih h]

/-- Positive ordered compositions of n of a fixed length r. -/
@[expose] public noncomputable def formalPositiveWords (r n : ℕ) : Finset (List ℕ) := by
  classical
  exact (formalPowerWords r n).filter (fun xs => ∀ j ∈ xs, 0 < j)

public theorem formalPositiveWords_mem (r n : ℕ) (xs : List ℕ) :
    xs ∈ formalPositiveWords r n ↔
      xs.length = r ∧ xs.sum = n ∧ ∀ j ∈ xs, 0 < j := by
  classical
  simp only [formalPositiveWords, Finset.mem_filter, formalPowerWords_mem, and_assoc]

/-- With A(0)=0, only positive indices contribute to a coefficient of A^r. -/
public theorem formal_coeff_pow_positive (A : PowerSeries ℝ)
    (h0 : PowerSeries.coeff 0 A = 0) (r n : ℕ) :
    PowerSeries.coeff n (A ^ r) =
      ∑ xs ∈ formalPositiveWords r n, vertexProduct (fun j => PowerSeries.coeff j A) xs := by
  classical
  rw [formal_coeff_pow_words, formalPositiveWords, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro xs hx
  by_cases hpos : ∀ j ∈ xs, 0 < j
  · rw [if_pos hpos]
  · have hz : 0 ∈ xs := by
      by_contra hnot
      apply hpos
      intro j hj
      by_contra hjpos
      have hj0 : j = 0 := by omega
      exact hnot (hj0 ▸ hj)
    rw [formal_vertex_zero (fun j => PowerSeries.coeff j A) h0 xs hz]
    simp [hpos]

/-- Powers of a series of zero constant term have no coefficients below their exponent. -/
public theorem formal_coeff_pow_vanish (A : PowerSeries ℝ)
    (h0 : PowerSeries.coeff 0 A = 0) (r n : ℕ) (h : n < r) :
    PowerSeries.coeff n (A ^ r) = 0 := by
  rw [formal_coeff_pow_positive A h0]
  apply Finset.sum_eq_zero
  intro xs hx
  obtain ⟨hl, hs, hp⟩ := (formalPositiveWords_mem r n xs).mp hx
  have hlen := delta_length_le_sum xs hp
  omega

end SiegelMajorant

#print axioms SiegelMajorant.formalPowerWords_mem
#print axioms SiegelMajorant.formal_coeff_pow_words
#print axioms SiegelMajorant.formal_vertex_zero
#print axioms SiegelMajorant.formalPositiveWords_mem
#print axioms SiegelMajorant.formal_coeff_pow_positive
#print axioms SiegelMajorant.formal_coeff_pow_vanish
