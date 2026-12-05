module

public import UedaTypeLinearization.MinimalStrategyCore

/-!
# Finite scalar bounds and the rank-one extension constant

UNCOMPILED / opt-in Round5 module.

This reuses the FIX15 core rather than rebuilding its coefficient extension.
The scalar extensions themselves remain explicit hypotheses. The new result
only removes the dimension factor in rank one and selects one bound for a
finite family. It must NOT be reported as constructing the singular extension
from the plane-curve equation. Also, the inherited scalar interface records
existence with estimates; it does not itself record linearity of the operator.
-/

@[expose] public section

open scoped Manifold ContDiff BigOperators
open Set

namespace Ueda.Extension

noncomputable section

variable {X E H J : Type} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  (I : ModelWithCorners ℂ E H) [ChartedSpace H X]

/-- Enlarging the numerical bound does not change the chosen extension domains. -/
theorem scalarBoundedExtension_mono {S V : Set X} {D D' : ℝ}
    (h : ScalarBoundedHolomorphicExtension I S V D) (hDD' : D ≤ D') :
    ScalarBoundedHolomorphicExtension I S V D' where
  ambient_open := h.ambient_open
  center_subset := h.center_subset
  factor_nonneg := h.factor_nonneg.trans hDD'
  extend := by
    intro a ha A hA hbound
    obtain ⟨F, hF, hEq, hnorm⟩ := h.extend a ha A hA hbound
    exact ⟨F, hF, hEq, fun x hx =>
      (hnorm x hx).trans (mul_le_mul_of_nonneg_right hDD' hA)⟩

/-- Finite selection of a common scalar bound. The constant is chosen once,
not after choosing a degree or a function to extend. -/
theorem exists_common_scalar_extension_bound [Fintype J]
    (S V : J → Set X) (regular : J → Prop) (D : J → ℝ)
    (hExt : ∀ j, ¬regular j → ScalarBoundedHolomorphicExtension I (S j) (V j) (D j)) :
    ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ j, ¬regular j →
      ScalarBoundedHolomorphicExtension I (S j) (V j) D₀ := by
  classical
  let D₀ : ℝ := 1 + ∑ j, max (D j) 0
  have hsum : 0 ≤ ∑ j, max (D j) 0 :=
    Finset.sum_nonneg (fun j _ => le_max_right _ _)
  refine ⟨D₀, by dsimp [D₀]; linarith, ?_⟩
  intro j hj
  apply scalarBoundedExtension_mono I (hExt j hj)
  have hjle : max (D j) 0 ≤ ∑ i, max (D i) 0 :=
    Finset.single_le_sum (fun i _ => le_max_right _ _) (Finset.mem_univ j)
  have hDj : D j ≤ max (D j) 0 := le_max_left _ _
  dsimp [D₀]
  linarith

/-- In rank one the Fischer-norm dimension cost in the existing core is 1
in EVERY degree. This uses the same arbitrary centre coefficients as the core. -/
theorem rankOne_degreePolynomialExtension_of_scalar
    (Z : Set X) (V : J → Set X) (regular : J → Prop)
    (r : ∀ j, regular j → HolomorphicRetraction I (Z ∩ V j) (V j))
    [DecidablePred regular] (D : ℝ) (hD : 1 ≤ D)
    (hExt : ∀ j, ¬regular j →
      ScalarBoundedHolomorphicExtension I (Z ∩ V j) (V j) D) (q : ℕ) :
    DegreePolynomialExtension (ι := Fin 1) I Z V regular r q D := by
  have hdim : (Fintype.card (Fin 1) *
      (Fintype.card (Fin 1) + q - 1).choose q : ℕ) = 1 := by
    simp only [Fintype.card_fin, Nat.one_mul]
    rw [show 1 + q - 1 = q by omega, Nat.choose_self]
  have h := degreePolynomialExtension_of_scalar (ι := Fin 1)
    I Z V regular r D hD hExt q
  simpa only [hdim, Nat.cast_one, Real.sqrt_one, mul_one] using h

/-- Finite geometric scalar constants produce ONE constant valid for all
rank-one homogeneous degrees. No small-divisor or infinite-type assumption. -/
theorem exists_uniform_rankOne_degree_extension [Fintype J]
    (Z : Set X) (V : J → Set X) (regular : J → Prop)
    (r : ∀ j, regular j → HolomorphicRetraction I (Z ∩ V j) (V j))
    [DecidablePred regular] (D : J → ℝ)
    (hExt : ∀ j, ¬regular j →
      ScalarBoundedHolomorphicExtension I (Z ∩ V j) (V j) (D j)) :
    ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ q : ℕ,
      DegreePolynomialExtension (ι := Fin 1) I Z V regular r q D₀ := by
  obtain ⟨D₀, hD₀, hExt₀⟩ :=
    exists_common_scalar_extension_bound I (fun j => Z ∩ V j) V regular D hExt
  exact ⟨D₀, hD₀, fun q =>
    rankOne_degreePolynomialExtension_of_scalar I Z V regular r D₀ hD₀ hExt₀ q⟩

end
end Ueda.Extension
