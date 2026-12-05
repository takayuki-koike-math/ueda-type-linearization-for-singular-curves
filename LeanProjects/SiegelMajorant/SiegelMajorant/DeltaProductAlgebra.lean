module

public import SiegelMajorant.DeltaSpineBounds
public import SiegelMajorant.LemmaII1_4
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Product algebra at the end of Lemma II.1.7

Koike's lecture notes v1.2, pp. 217–218, equations (81)–(82).
Use the denominator-cleared identities for Lambda products, and apply the
verified list version of the combinatorial inequality to the spine gaps
and the final block. No estimate on delta is assumed in these identities.
-/

namespace SiegelMajorant

/-- The ordinary real product of the entries in a natural-number list. -/
@[expose] public noncomputable def spineNatProduct (xs : List ℕ) : ℝ :=
  vertexProduct (fun n : ℕ => (n : ℝ)) xs

public theorem spineNatProduct_pos (xs : List ℕ)
    (hp : ∀ n ∈ xs, 0 < n) : 0 < spineNatProduct xs := by
  induction xs with
  | nil => simp [spineNatProduct, vertexProduct]
  | cons a xs ih =>
    simp only [spineNatProduct, vertexProduct] at ih ⊢
    exact mul_pos (Nat.cast_pos.mpr (hp a (by simp)))
      (ih (fun n hn => hp n (List.mem_cons_of_mem a hn)))

/-- The real power of a positive product is the product of real powers. -/
public theorem spine_rpow_product (α : ℝ) (xs : List ℕ)
    (hp : ∀ n ∈ xs, 0 < n) :
    vertexProduct (fun n : ℕ => (n : ℝ) ^ α) xs = (spineNatProduct xs) ^ α := by
  induction xs with
  | nil => simp [vertexProduct, spineNatProduct]
  | cons a xs ih =>
    have ht : ∀ n ∈ xs, 0 < n := fun n hn => hp n (List.mem_cons_of_mem a hn)
    have hprod := (spineNatProduct_pos xs ht).le
    have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have hi := ih ht
    change (a : ℝ) ^ α * vertexProduct (fun n : ℕ => (n : ℝ) ^ α) xs =
      ((a : ℝ) * spineNatProduct xs) ^ α
    rw [Real.mul_rpow ha hprod, hi]

/-- The Lambda product after multiplication by its positive denominator. -/
public theorem lambda_product_clear (α : ℝ) (xs : List ℕ)
    (hp : ∀ n ∈ xs, 0 < n) :
    vertexProduct (lambdaMajorant α) xs * (spineNatProduct xs) ^ (2 * α) =
      majorantN2 α ^ (xs.sum - xs.length) := by
  induction xs with
  | nil => simp [vertexProduct, spineNatProduct]
  | cons a xs ih =>
    have ha := hp a (by simp)
    have ht : ∀ n ∈ xs, 0 < n := fun n hn => hp n (List.mem_cons_of_mem a hn)
    have hlen := delta_length_le_sum xs ht
    have hidx : (a :: xs).sum - (a :: xs).length =
        (a - 1) + (xs.sum - xs.length) := by
      simp only [List.sum_cons, List.length_cons]
      omega
    have haR : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
    have hP := (spineNatProduct_pos xs ht).le
    have hcancel : lambdaMajorant α a * (a : ℝ) ^ (2 * α) =
        majorantN2 α ^ (a - 1) := by
      unfold lambdaMajorant
      exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos haR _).ne'
    change (lambdaMajorant α a * vertexProduct (lambdaMajorant α) xs) *
      ((a : ℝ) * spineNatProduct xs) ^ (2 * α) = _
    rw [Real.mul_rpow haR.le hP, hidx, pow_add]
    calc
      _ = (lambdaMajorant α a * (a : ℝ) ^ (2 * α)) *
          (vertexProduct (lambdaMajorant α) xs * (spineNatProduct xs) ^ (2 * α)) := by
        ac_rfl
      _ = _ := by rw [hcancel, ih ht]

/-- Combine the two Lambda products and the gap factors in (81).
The denominator is (X * Y^2)^alpha, where X and Y are the products of
xs and ys respectively. We state an equality with that denominator cleared. -/
public theorem lambda_weighted_product_clear (α : ℝ) (xs ys : List ℕ)
    (hx : ∀ n ∈ xs, 0 < n) (hy : ∀ n ∈ ys, 0 < n) :
    (vertexProduct (fun n : ℕ => (n : ℝ) ^ α) xs *
      vertexProduct (lambdaMajorant α) xs * vertexProduct (lambdaMajorant α) ys) *
        (spineNatProduct xs * spineNatProduct ys ^ 2) ^ α =
      majorantN2 α ^ (xs.sum + ys.sum - (xs.length + ys.length)) := by
  let X := spineNatProduct xs
  let Y := spineNatProduct ys
  let U := vertexProduct (lambdaMajorant α) xs
  let V := vertexProduct (lambdaMajorant α) ys
  have hX : 0 < X := spineNatProduct_pos xs hx
  have hY : 0 < Y := spineNatProduct_pos ys hy
  have hxx : X ^ (2 * α) = X ^ α * X ^ α := by
    rw [two_mul, Real.rpow_add hX]
  have hyy : Y ^ (2 * α) = Y ^ α * Y ^ α := by
    rw [two_mul, Real.rpow_add hY]
  have hD : (X * Y ^ 2) ^ α = X ^ α * Y ^ (2 * α) := by
    rw [pow_two, Real.mul_rpow hX.le (mul_nonneg hY.le hY.le),
      Real.mul_rpow hY.le hY.le, hyy]
  have hU : U * X ^ (2 * α) = majorantN2 α ^ (xs.sum - xs.length) :=
    lambda_product_clear α xs hx
  have hV : V * Y ^ (2 * α) = majorantN2 α ^ (ys.sum - ys.length) :=
    lambda_product_clear α ys hy
  have hxl := delta_length_le_sum xs hx
  have hyl := delta_length_le_sum ys hy
  have hidx : xs.sum + ys.sum - (xs.length + ys.length) =
      (xs.sum - xs.length) + (ys.sum - ys.length) := by omega
  rw [spine_rpow_product α xs hx]
  change (X ^ α * U * V) * (X * Y ^ 2) ^ α = _
  rw [hD, hidx, pow_add]
  calc
    _ = (U * X ^ (2 * α)) * (V * Y ^ (2 * α)) := by rw [hxx]; ring
    _ = _ := by rw [hU, hV]

/-- The real-valued list has the same sum as the natural-valued list. -/
public theorem spine_cast_list_sum (xs : List ℕ) :
    (List.map (fun n : ℕ => (n : ℝ)) xs).sum = (xs.sum : ℝ) := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]

/-- The real-valued list has the expected product. -/
public theorem spine_cast_list_prod (xs : List ℕ) :
    (List.map (fun n : ℕ => (n : ℝ)) xs).prod = spineNatProduct xs := by
  induction xs with
  | nil => simp [spineNatProduct, vertexProduct]
  | cons a xs ih =>
    simp only [List.map_cons, List.prod_cons, spineNatProduct, vertexProduct] at ih ⊢
    rw [ih]

/-- Lemma II.1.4 in the list representation needed for (82).
We use the proved list version of that lemma, deriving the floor bounds
from the natural-number hypotheses on the spine. -/
public theorem spine_combinatorial_bound (e : ℕ → ℝ) (k : ℕ)
    (d : DeltaSpine e k k) :
    (k : ℝ) ^ 3 ≤ (8 : ℝ) ^ (d.tail.length + d.finalBlock.length - 1) *
      (spineNatProduct (spineGapsFrom k d.tail) * spineNatProduct d.finalBlock ^ 2) := by
  let xs := spineGapsFrom k d.tail
  let ys := d.finalBlock
  let Xs := List.map (fun n : ℕ => (n : ℝ)) xs
  let Ys := List.map (fun n : ℕ => (n : ℝ)) ys
  have hx : ∀ n ∈ xs, 0 < n := spineGapsFrom_pos k d.tail d.chain_order
  have hs : 2 ≤ Ys.length := by
    change 2 ≤ (List.map (fun n : ℕ => (n : ℝ)) ys).length
    rw [List.length_map]
    exact d.final_length
  have hXp : ∀ a ∈ Xs, (1 : ℝ) ≤ a := by
    intro a ha
    change a ∈ List.map (fun n : ℕ => (n : ℝ)) xs at ha
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp ha
    exact_mod_cast (show 1 ≤ n from hx n hn)
  have hYp : ∀ a ∈ Ys, (1 : ℝ) ≤ a ∧ a ≤ ((k / 2 : ℕ) : ℝ) := by
    intro a ha
    change a ∈ List.map (fun n : ℕ => (n : ℝ)) ys at ha
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp ha
    have hh := d.final_small n hn
    constructor
    · exact_mod_cast (show 1 ≤ n from hh.1)
    · have hcap : n ≤ k / 2 := by omega
      exact_mod_cast hcap
  have hkSum : (k : ℝ) = Xs.sum + Ys.sum := by
    change (k : ℝ) = (List.map (fun n : ℕ => (n : ℝ)) xs).sum +
      (List.map (fun n : ℕ => (n : ℝ)) ys).sum
    rw [spine_cast_list_sum, spine_cast_list_sum, ← Nat.cast_add]
    exact congrArg (fun n : ℕ => (n : ℝ)) d.total_sum.symm
  have hlarge : k / 2 + 1 ≤ ys.sum := by
    have hh := d.final_large
    change k / 2 + 1 ≤ d.finalBlock.sum
    omega
  have hYs : ((k / 2 : ℕ) : ℝ) + 1 ≤ Ys.sum := by
    change ((k / 2 : ℕ) : ℝ) + 1 ≤ (List.map (fun n : ℕ => (n : ℝ)) ys).sum
    rw [spine_cast_list_sum]
    exact_mod_cast hlarge
  have h := a2_list_scaled k Xs Ys hs hXp hYp hkSum hYs
  change (k : ℝ) ^ 3 ≤ (8 : ℝ) ^
    ((List.map (fun n : ℕ => (n : ℝ)) xs).length +
      (List.map (fun n : ℕ => (n : ℝ)) ys).length - 1) *
    ((List.map (fun n : ℕ => (n : ℝ)) xs).prod *
      (List.map (fun n : ℕ => (n : ℝ)) ys).prod ^ 2) at h
  rw [List.length_map, List.length_map, spine_cast_list_prod, spine_cast_list_prod] at h
  change (k : ℝ) ^ 3 ≤ (8 : ℝ) ^ (xs.length + ys.length - 1) *
    (spineNatProduct xs * spineNatProduct ys ^ 2) at h
  have hlen : xs.length = d.tail.length := spineGapsFrom_length k d.tail
  rw [hlen] at h
  exact h

end SiegelMajorant

#print axioms SiegelMajorant.spineNatProduct_pos
#print axioms SiegelMajorant.spine_rpow_product
#print axioms SiegelMajorant.lambda_product_clear
#print axioms SiegelMajorant.lambda_weighted_product_clear
#print axioms SiegelMajorant.spine_cast_list_sum
#print axioms SiegelMajorant.spine_cast_list_prod
#print axioms SiegelMajorant.spine_combinatorial_bound
