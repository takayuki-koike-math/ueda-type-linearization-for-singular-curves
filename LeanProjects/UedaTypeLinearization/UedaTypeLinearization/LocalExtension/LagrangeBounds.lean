module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic

/-!
# The separated-node estimate used in manuscript §2.1 and Proposition 4.4

Authoring status: UNCOMPILED; opt-in Round5 target, not imported by the FIX15 root.

The polynomial is mathlib's actual `Lagrange.interpolate`, a linear map in
its values. We prove the estimate from its explicit finite product formula.
The estimate uses values at separated nodes, not a whole-disc supremum.
It is deliberately NOT claimed for coalescing nodes. The zero polynomial
and one-node case are included by using `degree : WithBot Nat`.
-/

open Polynomial Set
open scoped BigOperators

namespace Ueda.Extension

noncomputable section

variable {ι : Type*} [DecidableEq ι]

/-- The literal finite sum formula, evaluated at a complex number. -/
public theorem interpolate_eval_formula (s : Finset ι) (a v : ι → ℂ) (z : ℂ) :
    (Lagrange.interpolate s a v).eval z =
      ∑ i ∈ s, v i * ∏ j ∈ s.erase i, (z - a j) / (a i - a j) := by
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Polynomial.eval_mul, Polynomial.eval_C, Lagrange.basis, Polynomial.eval_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, div_eq_mul_inv]
  ring

/-- A positive separation constant implies injectivity on the index set. -/
public theorem injOn_of_separated (s : Finset ι) (a : ι → ℂ)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ ‖a i - a j‖) :
    Set.InjOn a (s : Set ι) := by
  intro i hi j hj hij
  by_contra hne
  have h := hsep i hi j hj hne
  rw [hij, sub_self, norm_zero] at h
  exact (not_le_of_gt hδ) h

/-- Bound one factor of a Lagrange basis polynomial. -/
public theorem norm_lagrange_factor_le {z ai aj : ℂ} {b b₀ δ : ℝ}
    (hb₀ : 0 ≤ b₀) (hδ : 0 < δ) (hz : ‖z‖ ≤ b) (haj : ‖aj‖ ≤ b₀)
    (hsep : δ ≤ ‖ai - aj‖) :
    ‖(z - aj) / (ai - aj)‖ ≤ (b + b₀) / δ := by
  have hnum : ‖z - aj‖ ≤ b + b₀ := (norm_sub_le z aj).trans (add_le_add hz haj)
  have hb : 0 ≤ b := (norm_nonneg z).trans hz
  rw [norm_div]
  exact (div_le_div_of_nonneg_right hnum (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left (add_nonneg hb hb₀) hδ hsep)

/-- The exact pointwise separated-node estimate in §2.1, with a finite
index set. Empty products give the correct constant when `s.card = 1`. -/
public theorem norm_interpolate_eval_le (s : Finset ι) (a v : ι → ℂ)
    (b b₀ δ M : ℝ) (hb₀ : 0 ≤ b₀) (hδ : 0 < δ) (hM : 0 ≤ M)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ b₀)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ ‖a i - a j‖)
    (hv : ∀ i ∈ s, ‖v i‖ ≤ M) (z : ℂ) (hz : ‖z‖ ≤ b) :
    ‖(Lagrange.interpolate s a v).eval z‖ ≤
      (s.card : ℝ) * ((b + b₀) / δ) ^ (s.card - 1) * M := by
  rw [interpolate_eval_formula]
  have hterm : ∀ i ∈ s,
      ‖v i * ∏ j ∈ s.erase i, (z - a j) / (a i - a j)‖ ≤
        M * ((b + b₀) / δ) ^ (s.card - 1) := by
    intro i hi
    rw [norm_mul]
    have hprod : ‖∏ j ∈ s.erase i, (z - a j) / (a i - a j)‖ ≤
        ((b + b₀) / δ) ^ (s.card - 1) := by
      rw [norm_prod]
      calc
        (∏ j ∈ s.erase i, ‖(z - a j) / (a i - a j)‖) ≤
            ∏ _j ∈ s.erase i, (b + b₀) / δ := by
          apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          intro j hj
          rcases Finset.mem_erase.mp hj with ⟨hji, hjs⟩
          exact norm_lagrange_factor_le hb₀ hδ hz (ha j hjs)
            (hsep i hi j hjs hji.symm)
        _ = ((b + b₀) / δ) ^ (s.card - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem hi]
    exact mul_le_mul (hv i hi) hprod (norm_nonneg _) hM
  calc
    ‖∑ i ∈ s, v i * ∏ j ∈ s.erase i, (z - a j) / (a i - a j)‖ ≤
        ∑ i ∈ s, ‖v i * ∏ j ∈ s.erase i, (z - a j) / (a i - a j)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, M * ((b + b₀) / δ) ^ (s.card - 1) :=
      Finset.sum_le_sum hterm
    _ = (s.card : ℝ) * ((b + b₀) / δ) ^ (s.card - 1) * M := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

/-- The same estimate for ANY polynomial of degree less than the number
of nodes, not only one already presented in Lagrange form. -/
public theorem norm_polynomial_eval_le_of_separated_values
    (s : Finset ι) (a : ι → ℂ) (p : ℂ[X])
    (hp : p.degree < (s.card : WithBot ℕ))
    (b b₀ δ M : ℝ) (hb₀ : 0 ≤ b₀) (hδ : 0 < δ) (hM : 0 ≤ M)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ b₀)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ ‖a i - a j‖)
    (hv : ∀ i ∈ s, ‖p.eval (a i)‖ ≤ M) (z : ℂ) (hz : ‖z‖ ≤ b) :
    ‖p.eval z‖ ≤ (s.card : ℝ) * ((b + b₀) / δ) ^ (s.card - 1) * M := by
  have hinj := injOn_of_separated s a δ hδ hsep
  have heq := Lagrange.eq_interpolate hinj hp
  calc
    ‖p.eval z‖ = ‖(Lagrange.interpolate s a (fun i => p.eval (a i))).eval z‖ :=
      congrArg (fun q : ℂ[X] => ‖q.eval z‖) heq
    _ ≤ _ := norm_interpolate_eval_le s a (fun i => p.eval (a i))
      b b₀ δ M hb₀ hδ hM ha hsep hv z hz

/-- A cardinality-indexed form matching the constant in Proposition 4.4. -/
public theorem norm_polynomial_eval_le_fin {κ : ℕ}
    (a : Fin κ → ℂ) (p : ℂ[X]) (hp : p.degree < (κ : WithBot ℕ))
    (b b₀ δ M : ℝ) (hb₀ : 0 ≤ b₀) (hδ : 0 < δ) (hM : 0 ≤ M)
    (ha : ∀ i, ‖a i‖ ≤ b₀)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖a i - a j‖)
    (hv : ∀ i, ‖p.eval (a i)‖ ≤ M) (z : ℂ) (hz : ‖z‖ ≤ b) :
    ‖p.eval z‖ ≤ (κ : ℝ) * ((b + b₀) / δ) ^ (κ - 1) * M := by
  simpa only [Finset.card_univ, Fintype.card_fin] using
    norm_polynomial_eval_le_of_separated_values Finset.univ a p
      (by simpa using hp) b b₀ δ M hb₀ hδ hM
      (fun i _ => ha i) (fun i _ j _ hij => hsep i j hij)
      (fun i _ => hv i) z hz

/-- Sensitivity to data, with the same uniform operator bound. -/
public theorem norm_interpolate_sub_eval_le (s : Finset ι) (a v w : ι → ℂ)
    (b b₀ δ M : ℝ) (hb₀ : 0 ≤ b₀) (hδ : 0 < δ) (hM : 0 ≤ M)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ b₀)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ ‖a i - a j‖)
    (hvw : ∀ i ∈ s, ‖v i - w i‖ ≤ M) (z : ℂ) (hz : ‖z‖ ≤ b) :
    ‖(Lagrange.interpolate s a v).eval z - (Lagrange.interpolate s a w).eval z‖ ≤
      (s.card : ℝ) * ((b + b₀) / δ) ^ (s.card - 1) * M := by
  have h := norm_interpolate_eval_le s a (v - w) b b₀ δ M
    hb₀ hδ hM ha hsep (by simpa only [Pi.sub_apply] using hvw) z hz
  simpa only [map_sub, Polynomial.eval_sub] using h

end
end Ueda.Extension
